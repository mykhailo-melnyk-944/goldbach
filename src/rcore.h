/*
 * rcore.h -- arithmetic core used by src/rscan.c.
 *
 * Copied from the arithmetic part of src/thmcheck.c (small sieve, deterministic
 * Miller-Rabin below 2^64, multiprecision Montgomery arithmetic with Miller-Rabin,
 * Pratt certificates for N < 2^126).  Compositeness reported by these routines is
 * always proved (divisor or failed Miller-Rabin round); "prp" = probable prime.
 */
#ifndef RCORE_H
#define RCORE_H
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


#endif /* RCORE_H */
