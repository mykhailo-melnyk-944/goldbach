/*
 * thmcheck.c -- independent checks for Theorems A-C and the new data of the note
 * "Goldbach partitions and the Sierpinski triangle" (November 2026).
 *
 * Written from scratch: no code is shared with astar.c or goldbach_ref.py.
 *
 * Notation.  s(m) = number of binary ones; p "submask" of m iff (p & m) == p.
 * For even n and an odd prime a, "a covers n" iff there are odd primes p, q with
 * p + q = n, q > a and p submask of n - a;  a*(n) = least such a.
 *
 * Arithmetic.
 *   - numbers < 2^64: deterministic Miller-Rabin with the bases 2,3,...,37
 *     (the first 12 primes; deterministic far beyond 2^64), 128-bit products;
 *   - larger numbers: own fixed-size multiprecision Montgomery arithmetic with
 *     64-bit limbs and Miller-Rabin.  A failed Miller-Rabin round (or a small
 *     divisor) PROVES compositeness.  "prp" means: passed all rounds (bases
 *     2..37), i.e. probable prime.  Large primes that matter (witnesses q of
 *     mode explicit) are PROVED prime by Pratt certificates (mode pratt / the
 *     CERT file of mode explicit), which are checked by an independent Python
 *     verifier (src/pratt_verify.py, tests/test_thmcheck.py).
 *
 * Modes (numbers in brackets refer to the task list of 2026-11-14)
 *   thmcheck classes LMAX          [1.1] for L = 2..LMAX: max over the odd classes r mod 2^L
 *                                        of the least prime = r (mod 2^L), and the class
 *   thmcheck smallpair N           [1.2] all even 10 <= n <= N: least Goldbach pair (p,q),
 *                                        L = bit length of p, a = least prime = q mod 2^L;
 *                                        checks a < q and p submask of n - a (Theorem A);
 *                                        also a*(n) by direct search (records, existence)
 *   thmcheck windows               [1.3] the nine records n = w + d of Table 2: number of
 *                                        Goldbach pairs n = p + q with p in (u, u+d), u submask of w
 *   thmcheck explicit K D [CERT]   [1.4] n = 2^K + D: full search shows that no odd prime
 *                                        a <= D covers n; witness pair for a = least prime > D;
 *                                        Pratt certificates of the witness primes >= 2^64 -> CERT
 *   thmcheck family D K0 L KMAX    [1.5] 2^k + D - pi composite for all odd primes pi < D,
 *                                        for all k = K0 (mod L), K0 <= k <= KMAX; divisors,
 *                                        orders of 2 and their lcm
 *   thmcheck dk KMIN KMAX [DMAX]   [1.6] D(k) = largest even d <= DMAX (default max(10000,200k)),
 *                                        d < 2^k, with 2^k + d - pi composite for all odd primes
 *                                        pi < d; D(k) itself is re-checked directly
 *   thmcheck cases DMAX NK KMAX    [1.7] for even 4 <= d <= DMAX and the first NK values
 *                                        k < KMAX with 2^k > d and the condition of [1.5]:
 *                                        checks a*(2^k + d) = least prime > d (KMAX <= 64)
 *   thmcheck pratt N               Pratt certificate for a decimal N < 2^126
 *   thmcheck prp K C1 C2           offsets c in [C1, C2] with 2^K + c probable prime (tests)
 *
 * Build:  python -m ziglang cc -O2 -o bin/thmcheck.exe src/thmcheck.c
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

typedef uint64_t u64;
typedef uint32_t u32;
typedef unsigned __int128 u128;

static void die(const char *msg)
{
    fprintf(stderr, "thmcheck error: %s\n", msg);
    exit(2);
}

/* ------------------------------------------------------------ small sieve */

static uint8_t *SV;   /* SV[i] = 1 iff i is prime, 0 <= i <= SVLIM */
static u64 SVLIM;
static u32 *PR;       /* all primes <= SVLIM, increasing; PR[0] = 2 */
static u64 NPR;

static void sieve_init(u64 lim)
{
    if (lim < 1000000) lim = 1000000;
    SVLIM = lim;
    SV = malloc(lim + 1);
    if (!SV) die("out of memory (sieve)");
    memset(SV, 1, lim + 1);
    SV[0] = 0;
    SV[1] = 0;
    for (u64 i = 2; i * i <= lim; i++)
        if (SV[i])
            for (u64 j = i * i; j <= lim; j += i) SV[j] = 0;
    NPR = 0;
    for (u64 i = 2; i <= lim; i++) NPR += SV[i];
    PR = malloc(NPR * sizeof(u32));
    if (!PR) die("out of memory (primes)");
    u64 c = 0;
    for (u64 i = 2; i <= lim; i++)
        if (SV[i]) PR[c++] = (u32)i;
}

static u64 next_prime_above(u64 x) /* least prime > x (x + 1 <= SVLIM region) */
{
    u64 y = x + 1;
    while (y <= SVLIM && !SV[y]) y++;
    if (y > SVLIM) die("next_prime_above: sieve too small");
    return y;
}

/* ------------------------------------------------------- 64-bit primality */

static u64 mulmod64(u64 a, u64 b, u64 m) { return (u64)((u128)a * b % m); }

static u64 powmod64(u64 b, u64 e, u64 m)
{
    u64 r = 1 % m;
    b %= m;
    while (e) {
        if (e & 1) r = mulmod64(r, b, m);
        b = mulmod64(b, b, m);
        e >>= 1;
    }
    return r;
}

static int sprp64(u64 n, u64 a) /* n odd, n > a */
{
    u64 d = n - 1;
    int s = 0;
    while (!(d & 1)) {
        d >>= 1;
        s++;
    }
    u64 x = powmod64(a, d, n);
    if (x == 1 || x == n - 1) return 1;
    for (int i = 1; i < s; i++) {
        x = mulmod64(x, x, n);
        if (x == n - 1) return 1;
        if (x == 1) return 0;
    }
    return 0;
}

static const u32 MRB[12] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};

static int isprime64(u64 n)
{
    if (n <= SVLIM) return SV[n];
    for (int i = 1; i < 170; i++) /* trial division by the primes 3..1013 */
        if (n % PR[i] == 0) return 0;
    if (!(n & 1)) return 0;
    for (int i = 0; i < 12; i++)
        if (!sprp64(n, MRB[i])) return 0;
    return 1;
}

/* ------------------------------------------------ multiprecision integers */

#define MAXL 48 /* 64-bit limbs: numbers < 2^3072 */

typedef struct {
    int n;          /* number of significant limbs (0 for the value 0) */
    u64 d[MAXL];    /* little endian; limbs >= n are always 0 */
} big;

static void big_norm(big *a)
{
    a->n = MAXL;
    while (a->n > 0 && a->d[a->n - 1] == 0) a->n--;
}

static void big_set(big *a, u64 x)
{
    memset(a, 0, sizeof *a);
    a->d[0] = x;
    a->n = x ? 1 : 0;
}

static void big_add_u64(big *a, u64 x)
{
    u64 c = x;
    for (int i = 0; c; i++) {
        if (i >= MAXL) die("big overflow");
        u64 s = a->d[i] + c;
        c = s < c;
        a->d[i] = s;
    }
    big_norm(a);
}

static void big_sub_u64(big *a, u64 x) /* requires a >= x */
{
    u64 b = x;
    for (int i = 0; b; i++) {
        if (i >= MAXL) die("big underflow");
        u64 v = a->d[i];
        a->d[i] = v - b;
        b = v < b;
    }
    big_norm(a);
}

static void big_pow2_add(big *a, int k, u64 add) /* a = 2^k + add */
{
    if (k < 0 || k / 64 >= MAXL) die("exponent too large");
    memset(a, 0, sizeof *a);
    a->d[k / 64] = 1ULL << (k % 64);
    big_norm(a);
    big_add_u64(a, add);
}

static int big_bitlen(const big *a)
{
    if (!a->n) return 0;
    return 64 * (a->n - 1) + 64 - __builtin_clzll(a->d[a->n - 1]);
}

static int big_bit(const big *a, int i) { return (int)((a->d[i / 64] >> (i % 64)) & 1); }

static void big_shr(big *a, int s)
{
    int w = s / 64, b = s % 64;
    for (int i = 0; i < MAXL; i++) {
        u64 lo = (i + w < MAXL) ? a->d[i + w] >> b : 0;
        u64 hi = (b && i + w + 1 < MAXL) ? a->d[i + w + 1] << (64 - b) : 0;
        a->d[i] = lo | hi;
    }
    big_norm(a);
}

static u64 big_mod_u64(const big *a, u64 m)
{
    u128 r = 0;
    for (int i = a->n - 1; i >= 0; i--) r = ((r << 64) | a->d[i]) % m;
    return (u64)r;
}

static void big_to_dec(const big *a, char *out)
{
    big t = *a;
    u64 ch[80];
    int nc = 0;
    const u64 B = 1000000000000000000ULL;
    if (!t.n) {
        strcpy(out, "0");
        return;
    }
    while (t.n) {
        u128 r = 0;
        for (int i = t.n - 1; i >= 0; i--) {
            u128 cur = (r << 64) | t.d[i];
            t.d[i] = (u64)(cur / B);
            r = cur % B;
        }
        big_norm(&t);
        ch[nc++] = (u64)r;
    }
    int pos = sprintf(out, "%llu", (unsigned long long)ch[nc - 1]);
    for (int i = nc - 2; i >= 0; i--) pos += sprintf(out + pos, "%018llu", (unsigned long long)ch[i]);
}

static int big_from_dec(big *a, const char *s)
{
    big_set(a, 0);
    if (!*s) return 0;
    for (; *s; s++) {
        if (*s < '0' || *s > '9') return 0;
        u64 c = (u64)(*s - '0');
        for (int i = 0; i < MAXL; i++) {
            u128 v = (u128)a->d[i] * 10 + c;
            a->d[i] = (u64)v;
            c = (u64)(v >> 64);
        }
        if (c) die("decimal number too large");
    }
    big_norm(a);
    return 1;
}

static void big_from_u128(big *a, u128 x)
{
    big_set(a, (u64)x);
    a->d[1] = (u64)(x >> 64);
    big_norm(a);
}

/* ---------------------------------------------------- Montgomery (CIOS) */

typedef struct {
    int n;           /* limbs of the modulus */
    u64 m[MAXL];     /* modulus N (odd) */
    u64 minv;        /* -N^{-1} mod 2^64 */
    u64 one[MAXL];   /* R mod N, R = 2^(64n): Montgomery form of 1 */
    u64 mone[MAXL];  /* N - (R mod N): Montgomery form of -1 */
} mont;

static int geq_mod(const u64 *t, u64 top, const u64 *m, int n) /* (top:t) >= m ? */
{
    if (top) return 1;
    for (int i = n - 1; i >= 0; i--)
        if (t[i] != m[i]) return t[i] > m[i];
    return 1;
}

static u64 sub_mod(u64 *t, const u64 *m, int n) /* t -= m (n limbs), returns borrow */
{
    u64 br = 0;
    for (int i = 0; i < n; i++) {
        u64 v = t[i], mi = m[i];
        u64 x = v - mi, b1 = v < mi;
        u64 y = x - br, b2 = x < br;
        t[i] = y;
        br = b1 | b2;
    }
    return br;
}

static void mont_init(mont *M, const big *N)
{
    if (N->n == 0 || !(N->d[0] & 1) || (N->n == 1 && N->d[0] < 3)) die("mont: modulus must be odd and > 2");
    int n = N->n;
    M->n = n;
    memset(M->m, 0, sizeof M->m);
    memcpy(M->m, N->d, (size_t)n * 8);
    u64 x = N->d[0]; /* Newton iteration for N^{-1} mod 2^64 (x correct to 3 bits) */
    for (int i = 0; i < 6; i++) x *= 2 - N->d[0] * x;
    if (x * N->d[0] != 1) die("mont: inverse failed");
    M->minv = (u64)0 - x;
    u64 t[MAXL];
    memset(t, 0, sizeof t);
    t[0] = 1;
    for (int i = 0; i < 64 * n; i++) { /* t = 2^(64n) mod N by doubling */
        u64 top = t[n - 1] >> 63;
        for (int j = n - 1; j > 0; j--) t[j] = (t[j] << 1) | (t[j - 1] >> 63);
        t[0] <<= 1;
        if (geq_mod(t, top, M->m, n)) sub_mod(t, M->m, n);
    }
    memset(M->one, 0, sizeof M->one);
    memcpy(M->one, t, (size_t)n * 8);
    memset(M->mone, 0, sizeof M->mone);
    memcpy(M->mone, M->m, (size_t)n * 8);
    sub_mod(M->mone, M->one, n);
}

static void mont_mul(u64 *r, const u64 *a, const u64 *b, const mont *M) /* r = a*b/R mod N */
{
    int n = M->n;
    u64 t[MAXL + 2];
    memset(t, 0, (size_t)(n + 2) * 8);
    for (int i = 0; i < n; i++) {
        u64 C = 0, bi = b[i];
        for (int j = 0; j < n; j++) {
            u128 s = (u128)a[j] * bi + t[j] + C;
            t[j] = (u64)s;
            C = (u64)(s >> 64);
        }
        u128 s = (u128)t[n] + C;
        t[n] = (u64)s;
        t[n + 1] = (u64)(s >> 64);
        u64 q = t[0] * M->minv;
        s = (u128)q * M->m[0] + t[0];
        C = (u64)(s >> 64);
        for (int j = 1; j < n; j++) {
            s = (u128)q * M->m[j] + t[j] + C;
            t[j - 1] = (u64)s;
            C = (u64)(s >> 64);
        }
        s = (u128)t[n] + C;
        t[n - 1] = (u64)s;
        C = (u64)(s >> 64);
        t[n] = t[n + 1] + C;
    }
    if (geq_mod(t, t[n], M->m, n)) sub_mod(t, M->m, n);
    memcpy(r, t, (size_t)n * 8);
}

static void mont_mul_small(u64 *r, const u64 *a, u64 c, const mont *M) /* r = c*a mod N, small c */
{
    int n = M->n;
    u64 t[MAXL + 1], C = 0;
    for (int j = 0; j < n; j++) {
        u128 s = (u128)a[j] * c + C;
        t[j] = (u64)s;
        C = (u64)(s >> 64);
    }
    t[n] = C;
    while (geq_mod(t, t[n], M->m, n)) t[n] -= sub_mod(t, M->m, n);
    memcpy(r, t, (size_t)n * 8);
}

static void mont_pow_small(u64 *r, u64 base, const big *e, const mont *M) /* Montgomery form of base^e */
{
    int n = M->n;
    u64 x[MAXL];
    memcpy(x, M->one, (size_t)n * 8);
    for (int i = big_bitlen(e) - 1; i >= 0; i--) {
        mont_mul(x, x, x, M);
        if (big_bit(e, i)) mont_mul_small(x, x, base, M);
    }
    memcpy(r, x, (size_t)n * 8);
}

static int eqn(const u64 *a, const u64 *b, int n) { return memcmp(a, b, (size_t)n * 8) == 0; }

/* Miller-Rabin on a multiprecision odd N > 2^64 with the given bases.
 * Returns 0 as soon as a base proves N composite (*failbase = that base), 1 if all pass. */
static int mr_big(const big *N, const u32 *bases, int nb, u32 *failbase)
{
    mont M;
    mont_init(&M, N);
    big t = *N;
    big_sub_u64(&t, 1);
    int s = 0;
    while (!big_bit(&t, s)) s++;
    big_shr(&t, s);
    for (int k = 0; k < nb; k++) {
        u64 x[MAXL];
        mont_pow_small(x, bases[k], &t, &M);
        if (eqn(x, M.one, M.n) || eqn(x, M.mone, M.n)) continue;
        int pass = 0;
        for (int i = 1; i < s; i++) {
            mont_mul(x, x, x, &M);
            if (eqn(x, M.mone, M.n)) {
                pass = 1;
                break;
            }
            if (eqn(x, M.one, M.n)) break;
        }
        if (!pass) {
            if (failbase) *failbase = bases[k];
            return 0;
        }
    }
    return 1;
}

/* probable-prime test for any N; compositeness reported here is always proved */
static int is_prp_big(const big *N)
{
    if (N->n <= 1) return isprime64(N->n ? N->d[0] : 0);
    if (!(N->d[0] & 1)) return 0;
    for (int i = 1; i < 170; i++)
        if (big_mod_u64(N, PR[i]) == 0) return 0;
    return mr_big(N, MRB, 12, NULL);
}

/* 1 if N is proved composite (small divisor or failed Miller-Rabin round), else 0 */
static int proved_composite(const big *N)
{
    return !is_prp_big(N);
}

/* ------------------------------------------- Pratt certificates (N < 2^126) */

static void u128_to_dec(u128 x, char *out)
{
    big b;
    big_from_u128(&b, x);
    big_to_dec(&b, out);
}

static int is_prp_u128(u128 x)
{
    if ((x >> 64) == 0) return isprime64((u64)x);
    big b;
    big_from_u128(&b, x);
    return is_prp_big(&b);
}

static int pow_is_one(u64 a, u128 e, u128 N) /* a^e mod N == 1 ?  N odd > 2 */
{
    if ((N >> 64) == 0) {
        u64 n = (u64)N;
        return powmod64(a % n, (u64)e, n) == 1;
    }
    big Nb, eb;
    big_from_u128(&Nb, N);
    big_from_u128(&eb, e);
    mont M;
    mont_init(&M, &Nb);
    u64 x[MAXL];
    mont_pow_small(x, a, &eb, &M);
    return eqn(x, M.one, M.n);
}

static u128 gcd128(u128 a, u128 b)
{
    while (b) {
        u128 t = a % b;
        a = b;
        b = t;
    }
    return a;
}

static u128 limbs_to_u128(const u64 *x, int n) { return n == 1 ? (u128)x[0] : (((u128)x[1] << 64) | x[0]); }

static void rho_step(u64 *y, u64 c, const mont *M) /* y = y*y/R + c mod N */
{
    mont_mul(y, y, y, M);
    u64 t[MAXL + 1];
    memcpy(t, y, (size_t)M->n * 8);
    t[M->n] = 0;
    u64 cc = c;
    for (int i = 0; cc && i <= M->n; i++) {
        u64 s = t[i] + cc;
        cc = s < cc;
        t[i] = s;
    }
    while (geq_mod(t, t[M->n], M->m, M->n)) t[M->n] -= sub_mod(t, M->m, M->n);
    memcpy(y, t, (size_t)M->n * 8);
}

static void absdiff(u64 *r, const u64 *x, const u64 *y, int n)
{
    int ge = 1;
    for (int i = n - 1; i >= 0; i--)
        if (x[i] != y[i]) {
            ge = x[i] > y[i];
            break;
        }
    memcpy(r, ge ? x : y, (size_t)n * 8);
    sub_mod(r, ge ? y : x, n);
}

static u128 rho_u128(u128 m) /* nontrivial factor of an odd composite m (Pollard-Brent) */
{
    big B;
    big_from_u128(&B, m);
    mont M;
    mont_init(&M, &B);
    int n = M.n;
    for (u64 c = 1; c < 500; c++) {
        u64 y[MAXL] = {0}, x[MAXL], q[MAXL], ys[MAXL], df[MAXL];
        y[0] = 2 + c;
        memcpy(q, M.one, (size_t)n * 8);
        u128 g = 1;
        u64 r = 1;
        do {
            memcpy(x, y, (size_t)n * 8);
            for (u64 i = 0; i < r; i++) rho_step(y, c, &M);
            u64 k = 0;
            while (k < r && g == 1) {
                memcpy(ys, y, (size_t)n * 8);
                u64 lim = (r - k < 128) ? r - k : 128;
                for (u64 i = 0; i < lim; i++) {
                    rho_step(y, c, &M);
                    absdiff(df, x, y, n);
                    mont_mul(q, q, df, &M);
                }
                g = gcd128(limbs_to_u128(q, n), m);
                k += lim;
            }
            r *= 2;
            if (r > (1ULL << 40)) die("rho: too many iterations");
        } while (g == 1);
        if (g == m) {
            do {
                rho_step(ys, c, &M);
                absdiff(df, x, ys, n);
                g = gcd128(limbs_to_u128(df, n), m);
            } while (g == 1);
        }
        if (g != m && g != 1) return g;
    }
    die("rho failed");
    return 0;
}

static int add_factor(u128 *f, int nf, u128 p)
{
    for (int i = 0; i < nf; i++)
        if (f[i] == p) return nf;
    if (nf >= 120) die("too many factors");
    f[nf++] = p;
    return nf;
}

static int split_factor(u128 m, u128 *f, int nf)
{
    if (m == 1) return nf;
    if (is_prp_u128(m)) return add_factor(f, nf, m);
    u128 g = rho_u128(m);
    nf = split_factor(g, f, nf);
    return split_factor(m / g, f, nf);
}

static int distinct_prime_factors(u128 m, u128 *f) /* m >= 2 */
{
    int nf = 0;
    for (u64 i = 0; i < NPR && PR[i] < 100000; i++) {
        u64 p = PR[i];
        if ((u128)p * p > m) break;
        if (m % p == 0) {
            nf = add_factor(f, nf, p);
            while (m % p == 0) m /= p;
        }
    }
    if (m > 1) nf = split_factor(m, f, nf);
    return nf;
}

#define PRATT_SMALL 1000000ULL /* primes below this are checked by trial division */

static u128 CERTD[4096];
static int NCERTD;

static void pratt_rec(u128 N, FILE *out)
{
    if (N < PRATT_SMALL) {
        if (!SV[(u64)N]) die("pratt: small factor is not prime");
        return;
    }
    for (int i = 0; i < NCERTD; i++)
        if (CERTD[i] == N) return;
    if (!(N & 1)) die("pratt: even number");
    if ((N >> 126) != 0) die("pratt: N >= 2^126");
    u128 f[128];
    int nf = distinct_prime_factors(N - 1, f);
    u64 wit = 0;
    for (u64 a = 2; a < 5000 && !wit; a++) {
        if (!pow_is_one(a, N - 1, N)) die("pratt: a^(N-1) != 1 mod N, N is composite");
        int ok = 1;
        for (int i = 0; i < nf && ok; i++)
            if (pow_is_one(a, (N - 1) / f[i], N)) ok = 0;
        if (ok) wit = a;
    }
    if (!wit) die("pratt: no witness found");
    char buf[64];
    u128_to_dec(N, buf);
    fprintf(out, "%s %llu", buf, (unsigned long long)wit);
    for (int i = 0; i < nf; i++) {
        u128_to_dec(f[i], buf);
        fprintf(out, " %s", buf);
    }
    fprintf(out, "\n");
    if (NCERTD >= 4096) die("pratt: too many certificates");
    CERTD[NCERTD++] = N;
    for (int i = 0; i < nf; i++) pratt_rec(f[i], out);
}

static int parse_u128(const char *s, u128 *x)
{
    big b;
    if (!big_from_dec(&b, s) || b.n > 2) return 0;
    *x = ((u128)b.d[1] << 64) | b.d[0];
    return 1;
}

/* ----------------------------------------------------------- 1.1 classes */

static void mode_classes(int LMAX)
{
    if (LMAX < 2 || LMAX > 16) die("classes: LMAX must be in 2..16");
    sieve_init(1ULL << (LMAX + 8));
    for (int L = 2; L <= LMAX; L++) {
        u64 Mod = 1ULL << L, need = Mod / 2, got = 0;
        u64 *best = calloc(Mod, sizeof(u64));
        if (!best) die("out of memory");
        for (u64 i = 1; i < NPR && got < need; i++) {
            u64 r = PR[i] & (Mod - 1);
            if (!best[r]) {
                best[r] = PR[i];
                got++;
            }
        }
        if (got < need) die("classes: sieve too small");
        u64 mx = 0, cls = 0;
        for (u64 r = 1; r < Mod; r += 2)
            if (best[r] > mx) {
                mx = best[r];
                cls = r;
            }
        printf("classes L=%d M=%llu class=%llu\n", L, (unsigned long long)mx, (unsigned long long)cls);
        free(best);
    }
}

/* --------------------------------------------------------- 1.2 smallpair */

static int bitlen64(u64 x) { return x ? 64 - __builtin_clzll(x) : 0; }

static u64 astar_sieve(u64 n) /* a*(n) by direct search, n <= SVLIM; 0 if none */
{
    for (u64 i = 1; i < NPR; i++) {
        u64 a = PR[i];
        if (a + 3 >= n) break;
        u64 m = n - a, h = m >> 1, s = h;
        for (;;) { /* all submasks s of h, p = 2s+1 runs over the odd submasks of m */
            u64 p = 2 * s + 1;
            if (p >= 3 && p < m && SV[p] && SV[n - p]) return a;
            if (!s) break;
            s = (s - 1) & h;
        }
    }
    return 0;
}

static void mode_smallpair(u64 N)
{
    sieve_init(N + 10);
    u64 nexc = 0, nviol = 0, nnone = 0, nincons = 0, maxA = 0, maxAn = 0, maxAbig = 0, maxP = 0, maxPn = 0;
    u64 best = 0, exc[64];
    for (u64 n = 10; n <= N; n += 2) {
        u64 p = 3;
        while (p <= n / 2 && !(SV[p] && SV[n - p])) p += 2;
        if (p > n / 2) {
            printf("GOLDBACH FAILS %llu\n", (unsigned long long)n);
            exit(1);
        }
        u64 q = n - p;
        if (p > maxP) {
            maxP = p;
            maxPn = n;
        }
        int L = bitlen64(p);
        u64 Mod = 1ULL << L, a = q & (Mod - 1);
        while (!SV[a]) a += Mod; /* terminates at a <= q, since q is prime */
        u64 as = astar_sieve(n);
        if (!as) nnone++;
        if (as > best) {
            best = as;
            printf("record %llu %llu\n", (unsigned long long)n, (unsigned long long)as);
        }
        if (a == q) {
            if (nexc < 64) exc[nexc] = n;
            nexc++;
            continue;
        }
        if (!(((n - a) & p) == p && q > a)) nviol++; /* Theorem A would be violated */
        if (as > a || !as) nincons++;
        if (a > maxA) {
            maxA = a;
            maxAn = n;
        }
        if (n > 648444 && a > maxAbig) maxAbig = a;
    }
    printf("exceptions:");
    for (u64 i = 0; i < nexc && i < 64; i++) printf(" %llu", (unsigned long long)exc[i]);
    printf("\n");
    printf("smallpair N=%llu exceptions=%llu thmA_violations=%llu no_vertex=%llu astar_gt_a=%llu\n",
           (unsigned long long)N, (unsigned long long)nexc, (unsigned long long)nviol,
           (unsigned long long)nnone, (unsigned long long)nincons);
    printf("max_vertexA=%llu at_n=%llu max_vertexA_n_gt_648444=%llu max_P=%llu at_n=%llu max_astar=%llu\n",
           (unsigned long long)maxA, (unsigned long long)maxAn, (unsigned long long)maxAbig,
           (unsigned long long)maxP, (unsigned long long)maxPn, (unsigned long long)best);
}

/* ----------------------------------------------------------- 1.3 windows */

struct rec {
    u64 n;
    int nw;
    int w[3];
    u64 d, astar;
};

static const struct rec RECS[9] = {
    {556ULL, 1, {9}, 44, 47},
    {2618ULL, 2, {11, 9}, 58, 59},
    {2642ULL, 2, {11, 9}, 82, 83},
    {16502ULL, 1, {14}, 118, 127},
    {786638ULL, 2, {19, 18}, 206, 211},
    {8388826ULL, 1, {23}, 218, 223},
    {16843016ULL, 2, {24, 16}, 264, 269},
    {201326986ULL, 2, {27, 26}, 394, 397},
    {17188266422ULL, 3, {34, 23, 13}, 438, 439},
};

static void mode_windows(void)
{
    sieve_init(1 << 22);
    for (int i = 0; i < 9; i++) {
        const struct rec *R = &RECS[i];
        u64 w = 0;
        int nu = 99;
        for (int j = 0; j < R->nw; j++) {
            w += 1ULL << R->w[j];
            if (R->w[j] < nu) nu = R->w[j];
        }
        int shape = (w + R->d == R->n) && (__builtin_popcountll(w) == R->nw) && R->nw <= 3 && R->d > 0 &&
                    !(R->d & 1) && R->d < (1ULL << nu);
        u64 cnt = 0, tested = 0;
        for (u64 u = w;; u = (u - 1) & w) { /* all submasks u of w */
            for (u64 r = 1; r < R->d; r += 2) {
                u64 p = u + r, q = R->n - p;
                tested++;
                if (p >= 3 && q >= 3 && isprime64(p) && isprime64(q)) cnt++;
            }
            if (!u) break;
        }
        printf("windows n=%llu w=%llu d=%llu s(w)=%d nu2(w)=%d shape_ok=%d windows=%d pairs_tested=%llu "
               "goldbach_pairs_in_windows=%llu least_prime_above_d=%llu table_astar=%llu\n",
               (unsigned long long)R->n, (unsigned long long)w, (unsigned long long)R->d, R->nw, nu, shape,
               1 << R->nw, (unsigned long long)tested, (unsigned long long)cnt,
               (unsigned long long)next_prime_above(R->d), (unsigned long long)R->astar);
    }
}

/* ---------------------------------------------------------- 1.4 explicit */

static void mode_explicit(int K, u64 D, const char *certfile)
{
    if (K < 3 || K > 120) die("explicit: K out of range");
    if (D < 4 || (D & 1) || (K < 64 && D >= (1ULL << K))) die("explicit: need even 4 <= D < 2^K");
    sieve_init(1 << 22);
    big n, x;
    char buf[1024];
    big_pow2_add(&n, K, D);
    big_to_dec(&n, buf);
    printf("explicit K=%d D=%llu n=%s\n", K, (unsigned long long)D, buf);

    /* (i) full search over all odd primes a <= D:  n - a = 2^K + c, c = D - a < 2^K, so the
     * submasks of n - a are u + r with u in {0, 2^K} and r a submask of c. */
    u64 na = 0, cand = 0, small_comp = 0, big_comp = 0, unresolved = 0;
    for (u64 i = 1; PR[i] <= D; i++) {
        u64 a = PR[i], c = D - a;
        na++;
        for (u64 r = c;; r = (r - 1) & c) {
            if (r & 1) {
                if (r >= 3) { /* u = 0: p = r, q = 2^K + D - r */
                    cand++;
                    if (!SV[r]) small_comp++;
                    else {
                        big_pow2_add(&x, K, D - r);
                        if (proved_composite(&x)) big_comp++;
                        else {
                            unresolved++;
                            printf("UNRESOLVED a=%llu p=%llu (q probable prime)\n", (unsigned long long)a,
                                   (unsigned long long)r);
                        }
                    }
                }
                if (r < c) { /* u = 2^K: p = 2^K + r, q = D - r > a */
                    cand++;
                    if (!SV[D - r]) small_comp++;
                    else {
                        big_pow2_add(&x, K, r);
                        if (proved_composite(&x)) big_comp++;
                        else {
                            unresolved++;
                            printf("UNRESOLVED a=%llu q=%llu (p probable prime)\n", (unsigned long long)a,
                                   (unsigned long long)(D - r));
                        }
                    }
                }
            }
            if (!r) break;
        }
    }
    printf("search_a_le_D odd_primes=%llu candidate_pairs=%llu small_member_composite=%llu "
           "big_member_proved_composite=%llu unresolved=%llu\n",
           (unsigned long long)na, (unsigned long long)cand, (unsigned long long)small_comp,
           (unsigned long long)big_comp, (unsigned long long)unresolved);

    /* (ii) condition of Theorem B (w = 2^K): n - pi composite for every odd prime pi < D */
    u64 npi = 0, ncomp = 0;
    for (u64 i = 1; PR[i] < D; i++) {
        npi++;
        big_pow2_add(&x, K, D - PR[i]);
        ncomp += proved_composite(&x);
    }
    printf("conditionB odd_primes_below_D=%llu n_minus_pi_proved_composite=%llu\n", (unsigned long long)npi,
           (unsigned long long)ncomp);

    /* (iii) witness for a1 = least prime > D:  n - a1 = 2^K - e, e = a1 - D, whose low K bits are
     * the complement of e - 1; an odd p < 2^K is a submask iff (p & (e-1)) == 0. */
    u64 a1 = next_prime_above(D), e = a1 - D, mask = e - 1;
    for (u64 p = 3; p < SVLIM; p += 2) {
        if ((p & mask) || !SV[p]) continue;
        big q, nm;
        big_pow2_add(&q, K, D);
        big_sub_u64(&q, p);
        if (!is_prp_big(&q)) continue;
        big_pow2_add(&nm, K, D); /* explicit re-check: p is a submask of n - a1 and q > a1 */
        big_sub_u64(&nm, a1);
        if ((nm.d[0] & p) != p || q.n < 1 || (q.n == 1 && q.d[0] <= a1)) die("explicit: witness check failed");
        big_to_dec(&q, buf);
        printf("witness a1=%llu p=%llu q=%s q_bits=%d\n", (unsigned long long)a1, (unsigned long long)p, buf,
               big_bitlen(&q));
        if (certfile) {
            FILE *f = fopen(certfile, "w");
            if (!f) die("cannot open certificate file");
            fprintf(f, "# Pratt certificate: n = 2^%d + %llu, a* = %llu, witness p = %llu, q = %s\n", K,
                    (unsigned long long)D, (unsigned long long)a1, (unsigned long long)p, buf);
            fprintf(f, "# line format: N a q1 ... qk  (a^(N-1) = 1 mod N, a^((N-1)/qi) != 1, qi = all prime "
                       "factors of N-1; primes < %llu by trial division)\n",
                    (unsigned long long)PRATT_SMALL);
            fprintf(f, "# prove %s\n# prove %llu\n", buf, (unsigned long long)p);
            if (q.n > 2 || (q.n == 2 && (q.d[1] >> 62))) die("witness too large for pratt");
            u128 qq = ((u128)q.d[1] << 64) | q.d[0];
            NCERTD = 0;
            pratt_rec(qq, f);
            pratt_rec(p, f);
            fclose(f);
            printf("certificate written to %s (%d lines)\n", certfile, NCERTD);
        }
        return;
    }
    die("explicit: no witness found");
}

/* ------------------------------------------------------------ 1.5 family */

static u64 ord2(u64 l) /* multiplicative order of 2 mod an odd prime l (l < SVLIM^2) */
{
    u64 m = l - 1, o = m;
    for (u64 i = 0; i < NPR && PR[i] * (u64)PR[i] <= m; i++) {
        u64 p = PR[i];
        if (m % p) continue;
        while (m % p == 0) m /= p;
        while (o % p == 0 && powmod64(2, o / p, l) == 1) o /= p;
    }
    if (m > 1 && powmod64(2, o / m, l) == 1) o /= m;
    return o;
}

static void mode_family(u64 D, int K0, u64 L, int KMAX)
{
    if (K0 < 2 || K0 > 60 || D >= (1ULL << K0) || (D & 1) || D < 4) die("family: need even 4 <= D < 2^K0, K0 <= 60");
    sieve_init(1 << 22);
    u64 npi = 0, chosen[256], orders[256], pis[256], lcm = 1, used[64];
    u64 allord[256][8];
    int nord[256], nall = 0, nused = 0, okL = 1;
    printf("family D=%llu K0=%d L=%llu KMAX=%d\n", (unsigned long long)D, K0, (unsigned long long)L, KMAX);
    for (u64 i = 1; PR[i] < D; i++) {
        u64 pi = PR[i], N = (1ULL << K0) + D - pi, m = N, best = 0, bo = 0;
        char fs[256];
        int pos = 0;
        fs[0] = 0;
        nord[nall] = 0;
        for (u64 j = 1; j < NPR && m > 1; j++) { /* N is odd */
            u64 l = PR[j];
            if (l * l > m) {
                l = m;
            } else if (m % l) continue;
            pos += sprintf(fs + pos, "%s%llu", pos ? "*" : "", (unsigned long long)l);
            while (m % l == 0) m /= l;
            u64 o = ord2(l);
            if (nord[nall] < 8) allord[nall][nord[nall]++] = o;
            if (L % o == 0 && !best) { /* smallest prime factor whose order divides L */
                best = l;
                bo = o;
            }
            if (m == 1) break;
        }
        if (m > 1) die("family: factorisation incomplete");
        nall++;
        if (!best) {
            okL = 0;
            printf("pi=%llu N=%llu=%s  no prime factor with ord_l(2) | L\n", (unsigned long long)pi,
                   (unsigned long long)N, fs);
            continue;
        }
        pis[npi] = pi;
        chosen[npi] = best;
        orders[npi] = bo;
        npi++;
        u64 g = lcm, b = bo;
        while (b) {
            u64 t = g % b;
            g = b;
            b = t;
        }
        lcm = lcm / g * bo;
        int seen = 0;
        for (int t = 0; t < nused; t++) seen |= used[t] == best;
        if (!seen) used[nused++] = best;
        printf("pi=%llu N=%llu=%s  l=%llu ord=%llu\n", (unsigned long long)pi, (unsigned long long)N, fs,
               (unsigned long long)best, (unsigned long long)bo);
    }
    printf("divisors used:");
    for (int i = 0; i < nused; i++) printf(" %llu(ord %llu)", (unsigned long long)used[i], (unsigned long long)ord2(used[i]));
    printf("\nlcm_of_orders=%llu given_L=%llu all_pi_have_divisor=%d\n", (unsigned long long)lcm,
           (unsigned long long)L, okL);
    /* least L' such that every N_pi has a prime factor l with ord_l(2) | L' */
    u64 Lmin = 0;
    for (u64 Lp = 1; Lp <= 10000000ULL && !Lmin; Lp++) {
        int ok = 1;
        for (int t = 0; t < nall && ok; t++) {
            int any = 0;
            for (int j = 0; j < nord[t] && !any; j++) any = (Lp % allord[t][j] == 0);
            ok = any;
        }
        if (ok) Lmin = Lp;
    }
    printf("least_possible_L=%llu (searched up to 10^7; 0 = none)\n", (unsigned long long)Lmin);
    if (!okL) return;
    /* the progression: divisibility by l_pi (proof) and, independently, Miller-Rabin */
    u64 nk = 0, nfail = 0;
    big x;
    for (int k = K0; k <= KMAX; k += (int)L) {
        int div_ok = 1, mr_ok = 1;
        for (u64 t = 0; t < npi; t++) {
            u64 l = chosen[t];
            u64 r = (powmod64(2, (u64)k, l) + (D - pis[t]) % l) % l;
            if (r != 0) div_ok = 0;
            if (k == K0 && (1ULL << K0) + D - pis[t] == l) div_ok = 0; /* would be the prime itself */
            big_pow2_add(&x, k, D - pis[t]);
            if (!proved_composite(&x)) mr_ok = 0;
        }
        nk++;
        if (!div_ok || !mr_ok) nfail++;
        printf("k=%d divisibility=%d proved_composite=%d\n", k, div_ok, mr_ok);
    }
    printf("family_summary D=%llu values_of_k=%llu failures=%llu\n", (unsigned long long)D, (unsigned long long)nk,
           (unsigned long long)nfail);
}

/* ---------------------------------------------------------------- 1.6 D(k) */

static void mode_dk(int kmin, int kmax, u64 dmax_override)
{
    sieve_init(1 << 22);
    const u64 Y = 1 << 21; /* sieving bound for 2^k + delta */
    for (int k = kmin; k <= kmax; k++) {
        u64 dmax = dmax_override ? dmax_override : (200ULL * (u64)k > 10000 ? 200ULL * (u64)k : 10000);
        if (k < 63 && dmax >= (1ULL << k)) dmax = (1ULL << k) - 2;
        if (dmax + 2 > SVLIM) die("dk: dmax too large for the sieve");
        uint8_t *comp = calloc(dmax + 2, 1), *kill = calloc(dmax + 2, 1);
        u64 *delta = malloc((dmax / 2 + 2) * sizeof(u64)), nd = 0;
        if (!comp || !kill || !delta) die("out of memory");
        big x;
        if (k >= 22) { /* sieve the odd delta in [1, dmax] by odd primes l <= Y (2^k > Y) */
            for (u64 i = 1; i < NPR && PR[i] <= Y; i++) {
                u64 l = PR[i], r = powmod64(2, (u64)k, l);
                u64 d0 = (l - r) % l; /* 2^k + delta = 0 mod l  <=>  delta = d0 mod l */
                if (!(d0 & 1)) d0 += l;
                for (u64 t = d0; t <= dmax; t += 2 * l) comp[t] = 1;
            }
        }
        for (u64 t = 1; t <= dmax; t += 2) {
            if (comp[t]) continue;
            int pr;
            if (k <= 61) pr = isprime64((1ULL << k) + t);
            else {
                big_pow2_add(&x, k, t);
                pr = is_prp_big(&x);
            }
            if (pr) delta[nd++] = t;
        }
        /* d is killed iff d = delta + pi with 2^k + delta prime and pi an odd prime */
        for (u64 j = 0; j < nd; j++)
            for (u64 i = 1; i < NPR && delta[j] + PR[i] <= dmax; i++) kill[delta[j] + PR[i]] = 1;
        u64 D = 0, nsurv = 0;
        for (u64 d = 2; d <= dmax; d += 2)
            if (!kill[d]) {
                D = d;
                nsurv++;
            }
        /* direct re-check of D: every 2^k + D - pi (odd prime pi < D) is proved composite */
        u64 npi = 0, ncomp = 0;
        for (u64 i = 1; PR[i] < D; i++) {
            npi++;
            if (k <= 61) ncomp += !isprime64((1ULL << k) + D - PR[i]);
            else {
                big_pow2_add(&x, k, D - PR[i]);
                ncomp += proved_composite(&x);
            }
        }
        printf("dk k=%d D=%llu dmax=%llu primes_in_window=%llu admissible_d=%llu check_pi=%llu proved_composite=%llu\n",
               k, (unsigned long long)D, (unsigned long long)dmax, (unsigned long long)nd,
               (unsigned long long)nsurv, (unsigned long long)npi, (unsigned long long)ncomp);
        fflush(stdout);
        free(comp);
        free(kill);
        free(delta);
    }
}

/* ------------------------------------------------------------- 1.7 cases */

/* does the odd prime a cover n?  exhaustive=1: all submasks (decreasing order);
 * otherwise increasing p until the first pair (or maxtries submasks).  Returns 1/0,
 * and -1 if the bounded search gave up. */
static int covers64(u64 n, u64 a, int exhaustive, u64 maxtries, u64 *wp)
{
    u64 m = n - a, h = m >> 1;
    if (exhaustive) {
        for (u64 s = h;; s = (s - 1) & h) {
            u64 p = 2 * s + 1;
            if (p >= 3 && p < m && isprime64(p) && isprime64(n - p)) {
                if (wp) *wp = p;
                return 1;
            }
            if (!s) break;
        }
        return 0;
    }
    u64 s = 0, tries = 0;
    do {
        u64 p = 2 * s + 1;
        if (p >= 3 && p < m && isprime64(p) && isprime64(n - p)) {
            if (wp) *wp = p;
            return 1;
        }
        s = (s - h) & h; /* next submask of h in increasing order */
    } while (s && ++tries < maxtries);
    return s ? -1 : 0;
}

static void mode_cases(u64 DMAX, int NK, int KMAX)
{
    if (KMAX > 64) die("cases: KMAX <= 64");
    sieve_init(1 << 22);
    u64 ncase = 0, nok = 0, nshort = 0;
    for (u64 d = 4; d <= DMAX; d += 2) {
        int got = 0;
        for (int k = 2; k < KMAX && got < NK; k++) {
            if (k < 63 && (1ULL << k) <= d) continue;
            u64 n = (1ULL << k) + d; /* < 2^64 for k <= 63 */
            int cond = 1;
            for (u64 i = 1; PR[i] < d && cond; i++)
                if (isprime64(n - PR[i])) cond = 0;
            if (!cond) continue;
            got++;
            ncase++;
            u64 a1 = next_prime_above(d), low_cover = 0, wp = 0;
            for (u64 i = 1; PR[i] <= d; i++)
                if (covers64(n, PR[i], 1, 0, NULL)) low_cover = PR[i];
            int c1 = covers64(n, a1, 0, 100000000ULL, &wp);
            int ok = (low_cover == 0 && c1 == 1);
            nok += ok;
            printf("case d=%llu k=%d a1=%llu cover_by_a_le_d=%llu a1_covers=%d p=%llu ok=%d\n",
                   (unsigned long long)d, k, (unsigned long long)a1, (unsigned long long)low_cover, c1,
                   (unsigned long long)wp, ok);
        }
        if (got < NK) {
            nshort++;
            printf("short d=%llu admissible_k=%d\n", (unsigned long long)d, got);
        }
    }
    printf("cases_summary cases=%llu ok=%llu d_with_fewer_k=%llu\n", (unsigned long long)ncase,
           (unsigned long long)nok, (unsigned long long)nshort);
}

/* ------------------------------------------------------------------ main */

int main(int argc, char **argv)
{
    if (argc < 2) {
        fprintf(stderr, "usage: see the header of src/thmcheck.c\n");
        return 2;
    }
    const char *m = argv[1];
    if (!strcmp(m, "classes") && argc == 3) mode_classes(atoi(argv[2]));
    else if (!strcmp(m, "smallpair") && argc == 3) mode_smallpair(strtoull(argv[2], NULL, 10));
    else if (!strcmp(m, "windows") && argc == 2) mode_windows();
    else if (!strcmp(m, "explicit") && (argc == 4 || argc == 5))
        mode_explicit(atoi(argv[2]), strtoull(argv[3], NULL, 10), argc == 5 ? argv[4] : NULL);
    else if (!strcmp(m, "family") && argc == 6)
        mode_family(strtoull(argv[2], NULL, 10), atoi(argv[3]), strtoull(argv[4], NULL, 10), atoi(argv[5]));
    else if (!strcmp(m, "dk") && (argc == 4 || argc == 5))
        mode_dk(atoi(argv[2]), atoi(argv[3]), argc == 5 ? strtoull(argv[4], NULL, 10) : 0);
    else if (!strcmp(m, "cases") && argc == 5)
        mode_cases(strtoull(argv[2], NULL, 10), atoi(argv[3]), atoi(argv[4]));
    else if (!strcmp(m, "pratt") && argc == 3) {
        sieve_init(1 << 22);
        u128 N;
        if (!parse_u128(argv[2], &N)) die("pratt: bad number (need decimal < 2^128)");
        printf("# prove %s\n", argv[2]);
        NCERTD = 0;
        pratt_rec(N, stdout);
    } else if (!strcmp(m, "prp") && argc == 5) {
        sieve_init(1 << 22);
        int K = atoi(argv[2]);
        u64 c1 = strtoull(argv[3], NULL, 10), c2 = strtoull(argv[4], NULL, 10);
        big x;
        for (u64 c = c1; c <= c2; c++) {
            big_pow2_add(&x, K, c);
            if (is_prp_big(&x)) printf("%llu\n", (unsigned long long)c);
        }
    } else {
        fprintf(stderr, "bad arguments; see the header of src/thmcheck.c\n");
        return 2;
    }
    return 0;
}
