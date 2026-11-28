"""
Fourth analysis script for the Sierpinski-Goldbach note.

The explicit vertex a_k(n) (Section "Binary structure"): for k >= 2 let d = n mod 2^k and let a_k(n)
be the least odd prime greater than d.  This script computes

  (1)  how often a*(n) = a_k(n) for some 2 <= k <= 16 among the even n <= 10^8 with a*(n) > 3,
       the same for a*(n) >= 11 with the control "previous prime" (it never covers n), and the
       out-of-sample share for 10^8 < n <= 6*10^10 with a*(n) >= 101 (all k);
  (2)  the rule R_k: try a_2(n), a_3(n), ... (distinct values, increasing k), then the remaining odd
       primes in increasing order; count the vertices tried until the first covering one.
       In-sample: all even n <= 2*10^7 with a*(n) > 3 (the set of the paper's `astar tries`);
       out-of-sample: all 10^8 < n <= 6*10^10 with a*(n) >= 101.

Every vertex a < a*(n) fails by the
definition of a*, and a*(n) covers n; so a covering test is needed only for list values a_k(n) > a*(n)
that the rule reaches before a*(n).  These tests enumerate all odd submasks p of n - a and test p and
n - p for primality (sieve below 2*10^7, deterministic Miller-Rabin above).

Inputs (read only):  data/astar_upto_1e8.bin   (a*(2i) as uint16, from `astar scan`)
                     data/hard101_6e10.txt   (all even n <= 6e10 with a*(n) >= 101)
Output:              output/tex/numbers4.tex, output/tex/numbers4_comma.tex   (macros \\num...)
Run from the repository root:  python src/analysis4.py      (about 2-4 minutes)
"""
from __future__ import annotations

import os
import re

import numpy as np

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
PAPER = os.path.join(ROOT, "output", "tex")
os.makedirs(PAPER, exist_ok=True)
ASTAR_BIN = os.path.join(ROOT, "data", "astar_upto_1e8.bin")
HARD101 = os.path.join(ROOT, "data", "hard101_6e10.txt")

X_P11 = 10**8          # P11 sample
K_P11 = 16             # k range 2..16 in the sample
AMIN_CTRL = 11         # control "previous prime" for a* >= 11
X_P12 = 2 * 10**7      # P12 sample (same set as `astar tries` in the paper)
X_OOS = 6 * 10**10     # out-of-sample bound
SIEVE = 1 << 25        # > X_P12; primes below are read from the sieve

NUM: dict[str, str] = {}


def num(name, value):
    NUM[name] = str(value)


def comma(v: str) -> str:
    return re.sub(r"(?<=\d)\.(?=\d)", "{,}", v)


def fmt_int(x: int) -> str:
    return str(int(x)) if abs(int(x)) < 10000 else f"{int(x):,}".replace(",", "\\,")


# ------------------------------------------------------------------ primes

def make_sieve(limit: int) -> np.ndarray:
    sv = np.ones(limit, dtype=bool)
    sv[:2] = False
    for p in range(2, int(limit ** 0.5) + 1):
        if sv[p]:
            sv[p * p::p] = False
    return sv


SV = make_sieve(SIEVE)
ODDP = np.nonzero(SV)[0]
ODDP = ODDP[ODDP > 2]
MR_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)   # deterministic for n < 3.3e24


def is_prime(n: int) -> bool:
    if n < SIEVE:
        return bool(SV[n]) if n >= 0 else False
    for p in MR_BASES:
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for b in MR_BASES:
        x = pow(b, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def next_odd_prime(x: int) -> int:
    """Least odd prime > x."""
    if x < ODDP[-1]:
        return int(ODDP[np.searchsorted(ODDP, x, side="right")])
    y = x + 1 if (x + 1) % 2 else x + 2
    while not is_prime(y):
        y += 2
    return y


def odd_prime_rank(a: int) -> int:
    """Number of odd primes <= a (a an odd prime below the sieve bound)."""
    return int(np.searchsorted(ODDP, a, side="right"))


def ak_list(n: int) -> list[int]:
    """Distinct values a_k(n), k = 2, 3, ..., bit_length(n), in increasing k, with a_k <= n - 5."""
    out: list[int] = []
    for k in range(2, n.bit_length() + 1):
        a = next_odd_prime(n % (1 << k))
        if a > n - 5:
            break
        if not out or a != out[-1]:
            out.append(a)
    return out


def covers(n: int, a: int) -> bool:
    """Does the odd prime a cover the even n?  (odd p submask of m = n - a, 3 <= p < m, p and n - p prime)"""
    m = n - a
    h = m >> 1
    s = h
    while True:
        p = 2 * s + 1
        if 3 <= p < m and is_prime(p) and is_prime(n - p):
            return True
        if s == 0:
            return False
        s = (s - 1) & h


def tries_rule(n: int, astar: int) -> tuple[int, str]:
    """Number of vertices tried by R_k until the first covering one, and how the search ended."""
    L = ak_list(n)
    t = 0
    for a in L:
        t += 1
        if a == astar:
            return t, "list"
        if a > astar and covers(n, a):
            return t, "list>a*"
    # fallback: the odd primes not in L, ascending; those below a* fail, a* covers
    below = odd_prime_rank(astar) - 1 - sum(1 for a in L if a < astar)
    return t + below + 1, "fallback"


# ------------------------------------------------------------------ P11

def load_sample(X: int):
    A = np.fromfile(ASTAR_BIN, dtype=np.uint16, count=X // 2 + 1).astype(np.int64)
    n = np.arange(A.size, dtype=np.int64) * 2
    sel = (n >= 10) & (A > 3)
    return n[sel], A[sel]


def section_p11():
    n, A = load_sample(X_P11)
    nextp = np.full(1 << K_P11, -1, dtype=np.int64)
    prevp = np.full(1 << K_P11, -1, dtype=np.int64)
    nxt = -1
    for x in range((1 << K_P11) - 1, -1, -1):
        nextp[x] = nxt
        if x > 2 and SV[x]:
            nxt = x
    prv = -1
    for x in range(1 << K_P11):
        prevp[x] = prv
        if x > 2 and SV[x]:
            prv = x
    nextp = np.maximum(nextp, 3)

    def matches(x, nn):
        hit = np.zeros(nn.size, dtype=bool)
        for k in range(2, K_P11 + 1):
            hit |= nextp[nn % (1 << k)] == x
        return hit

    share_all = matches(A, n).mean()
    m = A >= AMIN_CTRL
    nn, a = n[m], A[m]
    pm, pp = prevp[a], nextp[a]
    ok = (pm > 3) & (nn - pp >= 3)
    nn, a, pm = nn[ok], a[ok], pm[ok]
    share_11 = matches(a, nn).mean()
    share_prev = matches(pm, nn).mean()
    print(f"[P11] hard n <= {X_P11}: {n.size}; a* = a_k for some 2<=k<={K_P11}: {share_all:.4f}")
    print(f"[P11] a* >= {AMIN_CTRL}: {nn.size} n; a*: {share_11:.4f}; previous prime: {share_prev:.4f}")
    num("akHardN", fmt_int(n.size))
    num("akShareAll", f"{100 * share_all:.1f}")
    num("akShareEleven", f"{100 * share_11:.1f}")
    num("akElevenN", fmt_int(nn.size))
    num("akSharePrev", f"{100 * share_prev:.1f}")
    num("akKmax", K_P11)

    rows = [tuple(map(int, l.split())) for l in open(HARD101) if l[0] != "#"]
    oos = [(x, y) for x, y in rows if X_P11 < x <= X_OOS]
    inlist = [y in ak_list(x) for x, y in oos]
    share_oos = float(np.mean(inlist))
    print(f"[P11] out of sample {X_P11} < n <= {X_OOS}, a* >= 101: {len(oos)} n; a* = a_k(n): {share_oos:.4f}"
          f" ({len(oos) - sum(inlist)} exceptions)")
    num("akOosN", fmt_int(len(oos)))
    num("akOosShare", f"{100 * share_oos:.1f}")
    num("akOosExc", len(oos) - sum(inlist))
    return oos


# ------------------------------------------------------------------ P12

def section_p12(oos):
    n, A = load_sample(X_P12)
    res = [tries_rule(int(x), int(y)) for x, y in zip(n, A)]
    t = np.array([r[0] for r in res])
    kinds = [r[1] for r in res]
    asc = np.array([odd_prime_rank(int(y)) for y in A])
    fb = kinds.count("fallback")
    print(f"[P12] hard n <= {X_P12}: {n.size}; tries R_k {t.mean():.3f} (max {t.max()}), ascending {asc.mean():.3f};"
          f" ended: list {kinds.count('list')}, list>a* {kinds.count('list>a*')}, fallback {fb}")
    num("ruleHardN", fmt_int(n.size))
    num("ruleMean", f"{t.mean():.2f}")
    num("ruleAsc", f"{asc.mean():.2f}")
    num("ruleMax", int(t.max()))
    num("ruleFallback", fb)

    r2 = [tries_rule(x, y) for x, y in oos]
    t2 = np.array([r[0] for r in r2])
    k2 = [r[1] for r in r2]
    asc2 = np.array([odd_prime_rank(y) for _, y in oos])
    fb2 = k2.count("fallback")
    print(f"[P12] out of sample, a* >= 101: {len(oos)} n; tries R_k {t2.mean():.3f} (max {t2.max()}),"
          f" ascending {asc2.mean():.2f}; ended: list {k2.count('list')}, list>a* {k2.count('list>a*')}, fallback {fb2}")
    num("ruleOosMean", f"{t2.mean():.1f}")
    num("ruleOosAsc", f"{asc2.mean():.1f}")
    num("ruleOosMax", int(t2.max()))
    num("ruleOosFallback", fb2)


def write_numbers():
    for fname, conv in (("numbers4.tex", lambda v: v), ("numbers4_comma.tex", comma)):
        with open(os.path.join(PAPER, fname), "w") as fh:
            fh.write("% generated by src/analysis4.py -- do not edit\n")
            for k, v in sorted(NUM.items()):
                fh.write(f"\\newcommand{{\\num{k}}}{{{conv(v)}}}\n")


if __name__ == "__main__":
    oos = section_p11()
    section_p12(oos)
    write_numbers()
    print("[done]", len(NUM), "numbers")
