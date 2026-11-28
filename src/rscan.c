/*
 * rscan.c -- sieve-based scans (data/hard101_6e10.txt is the OUTLIST of `rscan hard`).
 * Independent of src/astar.c (own segmented sieve and scan), uses rcore.h for the small sieve.
 *
 * Modes
 *   rscan hard N B T OUTLIST
 *       all even 10 <= n <= N: a*(n) is computed exactly whenever a = 3 does not cover n;
 *       prints the counts of n <= X with a*(n) > 3, a*(n) >= 11 and a*(n) >= B for
 *       X = 10^2, ..., 10^k and X = N, the records of a*(n), and writes "n a*" for every n
 *       with a*(n) >= B to OUTLIST.  T threads.
 *   rscan mult X0 X1 COUNT SEED T
 *       COUNT random even n in [X0, X1): for every ordered Goldbach pair (p, q), p + q = n
 *       (odd primes), whether M(p, n) >= 1, i.e. some odd prime a < q has p submask of n - a;
 *       counts among the pairs with q > q0 for q0 = 0, 100, 1000, and the heuristic expectation
 *       sum exp(-E) of the number of uncovered pairs, E = pi_odd(q - 1) 2^(1 - s(p)) (naive model);
 *       refined model (carry criterion: p submask of n - a iff (q - a) & p = 0): N(p, q) = #{t even,
 *       2 <= t <= q - 3, t & p = 0}, E2 = N(p, q) pi_odd(q - 1) / ((q - 3) / 2), sum exp(-E2);
 *       zeroN = number of pairs with N(p, q) = 0 (uncovered for a structural reason).
 *   rscan lemma X THETA T
 *       the counting lemma for even 10 <= n <= X and H = X^THETA: E1 = #{n without a Goldbach
 *       pair p <= H < q}, bad = #{n with such pairs, in each of which q is the least prime of
 *       its class mod 2^L(p)}, and the bound pi(H) * H for bad (see mode_lemma below).
 *
 * Memory: an odd-only bit sieve up to N (N/16 bytes; 3.75 GB for N = 6e10).
 * Build:  cc -O2 -march=native -o bin/rscan src/rscan.c -lm -lpthread   (Linux / macOS)
 *         python -m ziglang cc -O2 -march=native -o bin/rscan.exe src/rscan.c   (Windows)
 */
#include "rcore.h"
#include <math.h>
#include <pthread.h>
#include <time.h>

static uint8_t *BS; /* bit i <-> odd number 2i+1 is prime */
static u64 BSN, NBYTES;
static u32 *BP;
static u64 NBP;

static inline int bp(u64 x)
{
    if (!(x & 1)) return x == 2;
    u64 i = x >> 1;
    return (BS[i >> 3] >> (i & 7)) & 1;
}

#define SEGB (1u << 16)
static u64 NSEG;
static long long segnext;

static void *sieve_worker(void *arg)
{
    (void)arg;
    for (;;) {
        long long sgi = __atomic_fetch_add(&segnext, 1, __ATOMIC_RELAXED);
        if ((u64)sgi >= NSEG) break;
        u64 b0 = (u64)sgi * SEGB, b1 = b0 + SEGB;
        if (b1 > NBYTES) b1 = NBYTES;
        u64 i0 = b0 * 8, i1 = b1 * 8; /* odd indices [i0, i1) */
        for (u64 k = 0; k < NBP; k++) {
            u64 l = BP[k], sq = l * l;
            if (sq > 2 * (i1 - 1) + 1) break;
            u64 lo = 2 * i0 + 1, st;
            if (sq >= lo) st = sq;
            else {
                st = (lo + l - 1) / l * l;
                if (!(st & 1)) st += l;
            }
            for (u64 j = st >> 1; j < i1; j += l) BS[j >> 3] &= (uint8_t)~(1u << (j & 7));
        }
    }
    return NULL;
}

static void big_sieve(u64 N, int T)
{
    clock_t t0 = clock();
    BSN = N;
    NBYTES = N / 16 + 1;
    BS = malloc(NBYTES);
    if (!BS) die("out of memory (big sieve)");
    memset(BS, 0xFF, NBYTES);
    BS[0] &= (uint8_t)~1u; /* 1 is not prime */
    u64 r = (u64)sqrt((double)N) + 2;
    sieve_init(r > 2000000 ? r : 2000000);
    BP = malloc(NPR * sizeof(u32));
    NBP = 0;
    for (u64 i = 1; i < NPR && PR[i] <= r; i++) BP[NBP++] = PR[i];
    NSEG = (NBYTES + SEGB - 1) / SEGB;
    segnext = 0;
    pthread_t th[64];
    for (int t = 0; t < T; t++) pthread_create(&th[t], NULL, sieve_worker, NULL);
    for (int t = 0; t < T; t++) pthread_join(th[t], NULL);
    fprintf(stderr, "# sieve up to %llu: %.1f s cpu\n", (unsigned long long)N, (double)(clock() - t0) / CLOCKS_PER_SEC);
}

/* ------------------------------------------------------------------ hard */

static int covers(u64 n, u64 a)
{
    u64 m = n - a, h = m >> 1;
    for (u64 s = h;; s = (s - 1) & h) {
        u64 p = 2 * s + 1;
        if (p >= 3 && p < m) {
            u64 q = n - p;
            if (bp(q) && bp(p)) return 1;
        }
        if (!s) break;
    }
    return 0;
}

static u32 astar_n(u64 n)
{
    for (u64 i = 1; i < NPR; i++) {
        u64 a = PR[i];
        if (a + 5 > n) return 0;
        if (covers(n, a)) return (u32)a;
    }
    return 0;
}

typedef struct {
    u64 n;
    u32 a;
} hit;

typedef struct {
    hit *v;
    u64 cnt, cap;
} hitvec;

static u64 HN;
static long long chunknext;
#define CHUNK (1ULL << 24)
static hitvec HV[64];

static void *hard_worker(void *arg)
{
    hitvec *V = arg;
    for (;;) {
        long long c = __atomic_fetch_add(&chunknext, 1, __ATOMIC_RELAXED);
        u64 lo = (u64)c * CHUNK, hi = lo + CHUNK;
        if (lo > HN) break;
        if (lo < 10) lo = 10;
        if (hi > HN + 1) hi = HN + 1;
        for (u64 n = lo; n < hi; n += 2) {
            if (covers(n, 3)) continue;
            u32 a = astar_n(n);
            if (V->cnt == V->cap) {
                V->cap = V->cap ? 2 * V->cap : 1 << 16;
                V->v = realloc(V->v, V->cap * sizeof(hit));
                if (!V->v) die("out of memory (hits)");
            }
            V->v[V->cnt].n = n;
            V->v[V->cnt].a = a;
            V->cnt++;
        }
    }
    return NULL;
}

static int cmp_hit(const void *x, const void *y)
{
    u64 a = ((const hit *)x)->n, b = ((const hit *)y)->n;
    return a < b ? -1 : a > b;
}

static void mode_hard(u64 N, u32 B, int T, const char *out)
{
    if (N % 2) N--;
    big_sieve(N, T);
    HN = N;
    chunknext = 0;
    pthread_t th[64];
    time_t w0 = time(NULL);
    for (int t = 0; t < T; t++) pthread_create(&th[t], NULL, hard_worker, &HV[t]);
    for (int t = 0; t < T; t++) pthread_join(th[t], NULL);
    u64 tot = 0;
    for (int t = 0; t < T; t++) tot += HV[t].cnt;
    hit *all = malloc((tot + 1) * sizeof(hit));
    u64 k = 0;
    for (int t = 0; t < T; t++) {
        memcpy(all + k, HV[t].v, HV[t].cnt * sizeof(hit));
        k += HV[t].cnt;
    }
    qsort(all, tot, sizeof(hit), cmp_hit);
    printf("# hard scan of even n in [10, %llu]: %ld s wall, %d threads\n", (unsigned long long)N,
           (long)(time(NULL) - w0), T);
    u32 best = 3;
    printf("record 10 3\n");
    for (u64 i = 0; i < tot; i++)
        if (all[i].a > best) {
            best = all[i].a;
            printf("record %llu %u\n", (unsigned long long)all[i].n, all[i].a);
        }
    u64 none = 0;
    for (u64 i = 0; i < tot; i++) none += all[i].a == 0;
    printf("uncovered_n_ge_10 %llu\n", (unsigned long long)none);
    u64 X = 100;
    u64 c3 = 0, c11 = 0, cB = 0, i = 0;
    for (;;) {
        u64 lim = X < N ? X : N;
        while (i < tot && all[i].n <= lim) {
            c3++;
            c11 += all[i].a >= 11 || all[i].a == 0;
            cB += all[i].a >= B || all[i].a == 0;
            i++;
        }
        printf("count X=%llu astar_gt3=%llu astar_ge11=%llu astar_ge%u=%llu\n", (unsigned long long)lim,
               (unsigned long long)c3, (unsigned long long)c11, B, (unsigned long long)cB);
        if (lim == N) break;
        X = (X > N / 10) ? N : X * 10;
    }
    FILE *f = fopen(out, "w");
    if (!f) die("cannot open output list");
    fprintf(f, "# even n <= %llu with a*(n) >= %u (rscan hard)\n", (unsigned long long)N, B);
    for (u64 j = 0; j < tot; j++)
        if (all[j].a >= B || all[j].a == 0) fprintf(f, "%llu %u\n", (unsigned long long)all[j].n, all[j].a);
    fclose(f);
}

/* ------------------------------------------------------------------ mult */

static u32 *PIP; /* prefix counts of primes for x <= 1e6: PIP[x] = pi(x) */

static double pi_approx(u64 x)
{
    if (x <= 1000000) return PIP[x];
    double l = log((double)x);
    return (double)x / l * (1 + 1 / l + 2 / (l * l) + 6 / (l * l * l));
}

typedef struct {
    u64 n;
    u64 tot[3], cov[3], zeroN[3];
    double pred[3], pred2[3];
} multres;

/* #{x : 0 <= x <= U, x & P == 0} (digit DP over the bits of U, high to low) */
static double count_free(u64 U, u64 P)
{
    double res = 0;
    for (int i = 63; i >= 0; i--) {
        if ((U >> i) & 1) {
            u64 below = i ? (~P) & ((1ULL << i) - 1) : 0;
            res += ldexp(1.0, __builtin_popcountll(below)); /* x_i = 0, lower bits free */
            if ((P >> i) & 1) return res;                    /* x_i = 1 not allowed */
        }
    }
    return res + 1; /* x = U */
}

static u64 *MN;
static multres *MR;
static long long mnext;
static long long MCOUNT;
static const u64 Q0[3] = {0, 100, 1000};

static void *mult_worker(void *arg)
{
    (void)arg;
    for (;;) {
        long long t = __atomic_fetch_add(&mnext, 1, __ATOMIC_RELAXED);
        if (t >= MCOUNT) break;
        u64 n = MN[t];
        multres *R = &MR[t];
        memset(R, 0, sizeof *R);
        R->n = n;
        /* iterate over odd primes p <= n - 3 by scanning sieve words */
        u64 maxi = (n - 3) >> 1; /* odd index of n - 3 */
        for (u64 w = 0; w * 64 <= maxi; w++) {
            u64 word;
            memcpy(&word, BS + w * 8, 8);
            while (word) {
                int b = __builtin_ctzll(word);
                word &= word - 1;
                u64 i = w * 64 + b;
                if (i > maxi || i == 0) continue;
                u64 p = 2 * i + 1;
                if (p < 3) continue;
                u64 q = n - p;
                if (q < 3 || !bp(q)) continue;
                int cov = 0;
                for (u64 m = (p + 1) | p; m <= n - 3; m = (m + 1) | p)
                    if (bp(n - m)) {
                        cov = 1;
                        break;
                    }
                double E = (pi_approx(q - 1) - 1) * ldexp(1.0, 1 - __builtin_popcountll(p));
                double pu = exp(-E);
                /* refined model: N(p, q) admissible even t = q - a (carry criterion), E2 */
                double Nt = q > 3 ? count_free(q - 3, p | 1) - 1 : 0;
                double E2 = q > 3 ? Nt * (pi_approx(q - 1) - 1) / ((double)(q - 3) / 2) : 0;
                double pu2 = exp(-E2);
                for (int z = 0; z < 3; z++)
                    if (q > Q0[z]) {
                        R->tot[z]++;
                        R->cov[z] += cov;
                        R->pred[z] += pu;
                        R->pred2[z] += pu2;
                        R->zeroN[z] += (Nt == 0);
                    }
            }
        }
    }
    return NULL;
}

static u64 rng_state;
static u64 rng(void)
{
    rng_state ^= rng_state << 13;
    rng_state ^= rng_state >> 7;
    rng_state ^= rng_state << 17;
    return rng_state;
}

static void mode_mult(u64 X0, u64 X1, long long COUNT, u64 seed, int T)
{
    big_sieve(X1, T);
    PIP = malloc((1000001) * sizeof(u32));
    u32 c = 0;
    for (u64 x = 0; x <= 1000000; x++) {
        c += SV[x];
        PIP[x] = c;
    }
    rng_state = seed * 0x9E3779B97F4A7C15ULL + 12345;
    MCOUNT = COUNT;
    MN = malloc(COUNT * sizeof(u64));
    MR = calloc(COUNT, sizeof(multres));
    for (long long i = 0; i < COUNT; i++) {
        u64 n = X0 + rng() % (X1 - X0);
        n &= ~1ULL;
        if (n < 10) n = 10;
        MN[i] = n;
    }
    mnext = 0;
    time_t w0 = time(NULL);
    pthread_t th[64];
    for (int t = 0; t < T; t++) pthread_create(&th[t], NULL, mult_worker, NULL);
    for (int t = 0; t < T; t++) pthread_join(th[t], NULL);
    printf("# mult sample: %lld random even n in [%llu, %llu), seed %llu, %ld s wall\n", COUNT,
           (unsigned long long)X0, (unsigned long long)X1, (unsigned long long)seed, (long)(time(NULL) - w0));
    u64 S[3] = {0}, C[3] = {0}, Z0[3] = {0};
    double P[3] = {0}, P2[3] = {0}, minfrac = 1;
    for (long long i = 0; i < COUNT; i++) {
        multres *R = &MR[i];
        printf("n %llu", (unsigned long long)R->n);
        for (int z = 0; z < 3; z++) {
            printf(" q0=%llu:%llu/%llu:pred_unc=%.3f:pred2_unc=%.3f:zeroN=%llu", (unsigned long long)Q0[z],
                   (unsigned long long)R->cov[z], (unsigned long long)R->tot[z], R->pred[z], R->pred2[z],
                   (unsigned long long)R->zeroN[z]);
            S[z] += R->tot[z];
            C[z] += R->cov[z];
            P[z] += R->pred[z];
            P2[z] += R->pred2[z];
            Z0[z] += R->zeroN[z];
        }
        printf("\n");
        if (R->tot[0] && (double)R->cov[0] / R->tot[0] < minfrac) minfrac = (double)R->cov[0] / R->tot[0];
    }
    for (int z = 0; z < 3; z++)
        printf("summary q0=%llu pairs=%llu covered=%llu uncovered=%llu predicted_uncovered=%.2f "
               "predicted2_uncovered=%.2f zeroN=%llu\n",
               (unsigned long long)Q0[z], (unsigned long long)S[z], (unsigned long long)C[z],
               (unsigned long long)(S[z] - C[z]), P[z], P2[z], (unsigned long long)Z0[z]);
    printf("summary min_C(n)=%.6f\n", minfrac);
}

/* ------------------------------------------------------------------ lemma */

/* Counting lemma behind "Conjecture 3 for almost all n": an even n that has a Goldbach
 * representation n = p + q with p <= H but is NOT covered must have, for every such
 * representation, q = the least prime of its class modulo 2^L(p), L(p) = bit length of p.
 * For even 10 <= n <= X and H = X^theta this mode counts
 *   E1  = #{n : no representation with odd primes p <= H < q},
 *   bad = #{n : representations with p <= H exist, and in each of them q is the least prime of
 *           its class mod 2^L(p)}   (so Theorem A gives no vertex),
 * and compares bad with the bound pi(H) * H. */
static void mode_lemma(u64 X, double theta, int T)
{
    big_sieve(X, T);
    u64 H = (u64)pow((double)X, theta);
    int Lmax = 64 - __builtin_clzll(H);
    /* least prime in each odd class mod 2^L, L = 2..Lmax */
    u64 **lp = calloc(Lmax + 1, sizeof(u64 *));
    for (int L = 2; L <= Lmax; L++) {
        u64 M = 1ULL << L, need = M / 2, got = 0;
        lp[L] = calloc(M, sizeof(u64));
        for (u64 x = 3; got < need && x <= X; x += 2)
            if (bp(x) && !lp[L][x & (M - 1)]) {
                lp[L][x & (M - 1)] = x;
                got++;
            }
        if (got < need) die("lemma: sieve too small for the least primes");
    }
    u64 E1 = 0, bad = 0, piH = 0;
    for (u64 p = 3; p <= H; p += 2) piH += bp(p);
    for (u64 n = 10; n <= X; n += 2) {
        int anyrep = 0, good = 0;
        for (u64 p = 3; p <= H && 2 * p < n; p += 2) {
            if (!bp(p) || !bp(n - p)) continue;
            anyrep = 1;
            u64 q = n - p;
            int L = 64 - __builtin_clzll(p);
            if (lp[L][q & ((1ULL << L) - 1)] != q) {
                good = 1;
                break;
            }
        }
        if (!anyrep) E1++;
        else if (!good) bad++;
    }
    printf("lemma X=%llu theta=%.3f H=%llu pi_odd(H)=%llu E1=%llu bad=%llu bound_piH_times_H=%llu\n",
           (unsigned long long)X, theta, (unsigned long long)H, (unsigned long long)piH, (unsigned long long)E1,
           (unsigned long long)bad, (unsigned long long)(piH * H));
}

int main(int argc, char **argv)
{
    if (argc >= 5 && !strcmp(argv[1], "lemma"))
        mode_lemma(strtoull(argv[2], NULL, 10), atof(argv[3]), atoi(argv[4]));
    else if (argc >= 6 && !strcmp(argv[1], "hard"))
        mode_hard(strtoull(argv[2], NULL, 10), (u32)atoi(argv[3]), atoi(argv[4]), argv[5]);
    else if (argc >= 7 && !strcmp(argv[1], "mult"))
        mode_mult(strtoull(argv[2], NULL, 10), strtoull(argv[3], NULL, 10), atoll(argv[4]),
                  strtoull(argv[5], NULL, 10), atoi(argv[6]));
    else
        die("usage: see the header of src/rscan.c");
    return 0;
}
