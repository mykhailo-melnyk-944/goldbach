"""(g) src/rscan.c against independent brute-force Python code on small inputs.

Build first (see README):
    cc -O2 -march=native -o bin/rscan src/rscan.c -lm -lpthread          (Linux / macOS)
    python -m ziglang cc -O2 -march=native -o bin/rscan.exe src/rscan.c    (Windows)
"""
import math
import os
import re
import subprocess

import pytest

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
RSCAN = os.path.join(ROOT, "bin", "rscan.exe" if os.name == "nt" else "rscan")


def run(*args):
    if not os.path.exists(RSCAN):
        pytest.skip("bin/rscan not built (see README)")
    out = subprocess.run([RSCAN, *map(str, args)], capture_output=True, text=True, cwd=ROOT)
    if out.returncode != 0:
        raise AssertionError(out.stderr)
    return out.stdout


# ------------------------------------------------------------------ Python side (independent)

SMALL_PRIMES = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41]


def is_prime(n):
    """Miller-Rabin with the first 13 primes: deterministic for n < 3.3e24."""
    if n < 2:
        return False
    for p in SMALL_PRIMES:
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in SMALL_PRIMES:
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def submasks(m):
    s = m
    while True:
        yield s
        if s == 0:
            return
        s = (s - 1) & m


def covers(n, a):
    m = n - a
    for p in submasks(m):
        if p % 2 == 1 and 3 <= p < m and is_prime(p) and is_prime(n - p):
            return True
    return False


def astar(n):
    for a in range(3, n - 4, 2):
        if is_prime(a) and covers(n, a):
            return a
    return 0


def popcount(x):
    return bin(x).count("1")


# ------------------------------------------------------------------ rscan modes


def test_hard_against_python(tmp_path):
    """`rscan hard`: records, counts and the list of n with a*(n) >= B (the mode behind data/hard101_6e10.txt)."""
    N, B = 20000, 31
    lst = tmp_path / "hard.txt"
    out = run("hard", N, B, 1, lst)
    a = {n: astar(n) for n in range(10, N + 1, 2)}
    rec, best = [(10, 3)], 3
    for n in range(10, N + 1, 2):
        if a[n] > best:
            best = a[n]
            rec.append((n, a[n]))
    got_rec = [tuple(map(int, ln.split()[1:])) for ln in out.splitlines() if ln.startswith("record")]
    assert got_rec == rec
    counts = 0
    for ln in out.splitlines():
        if ln.startswith("count"):
            counts += 1
            t = dict(kv.split("=") for kv in ln.split()[1:])
            X = int(t["X"])
            vals = [a[n] for n in range(10, X + 1, 2)]
            assert int(t["astar_gt3"]) == sum(v != 3 for v in vals)
            assert int(t["astar_ge11"]) == sum(v >= 11 or v == 0 for v in vals)
            assert int(t[f"astar_ge{B}"]) == sum(v >= B or v == 0 for v in vals)
    assert counts > 0
    listed = [tuple(map(int, ln.split())) for ln in lst.read_text().splitlines() if not ln.startswith("#")]
    assert listed == [(n, a[n]) for n in range(10, N + 1, 2) if a[n] >= B or a[n] == 0]


def test_hard_list_is_prefix_of_data_file(tmp_path):
    """`rscan hard` up to 2*10^6 reproduces the beginning of data/hard101_6e10.txt."""
    N = 2 * 10**6
    lst = tmp_path / "hard101.txt"
    run("hard", N, 101, 2, lst)
    rows = lambda text: [tuple(map(int, ln.split())) for ln in text.splitlines() if ln.strip() and ln[0] != "#"]
    got = rows(lst.read_text())
    with open(os.path.join(ROOT, "data", "hard101_6e10.txt")) as fh:
        want = [r for r in rows(fh.read()) if r[0] <= N]
    assert got == want and len(got) > 0


def test_mult_against_python():
    """`rscan mult`: per n, pairs with q > q0, covered pairs (exact), naive and refined predictions, zeroN."""
    out = run("mult", 1000, 4000, 12, 42, 1)
    pi = [0] * 4001
    for x in range(1, 4001):
        pi[x] = pi[x - 1] + is_prime(x)
    lines = [ln for ln in out.splitlines() if ln.startswith("n ")]
    assert len(lines) == 12
    for ln in lines:
        parts = ln.split()
        n = int(parts[1])
        tot = [0, 0, 0]
        cov = [0, 0, 0]
        pred = [0.0, 0.0, 0.0]
        pred2 = [0.0, 0.0, 0.0]
        zero = [0, 0, 0]
        for p in range(3, n - 2, 2):
            q = n - p
            if not (is_prime(p) and is_prime(q)):
                continue
            c = any(is_prime(a) and (p & (n - a)) == p for a in range(3, q, 2))
            E = (pi[q - 1] - 1) * 2.0 ** (1 - popcount(p))
            Nt = sum(1 for t in range(2, q - 2, 2) if t & p == 0)
            E2 = Nt * (pi[q - 1] - 1) / ((q - 3) / 2) if q > 3 else 0.0
            for z, q0 in enumerate((0, 100, 1000)):
                if q > q0:
                    tot[z] += 1
                    cov[z] += c
                    pred[z] += math.exp(-E)
                    pred2[z] += math.exp(-E2)
                    zero[z] += Nt == 0
        for z, tok in enumerate(parts[2:5]):
            m = re.match(r"q0=(\d+):(\d+)/(\d+):pred_unc=([\d.]+):pred2_unc=([\d.]+):zeroN=(\d+)", tok)
            assert m, tok
            assert (int(m.group(2)), int(m.group(3))) == (cov[z], tot[z])
            assert abs(float(m.group(4)) - pred[z]) < 2e-3
            assert abs(float(m.group(5)) - pred2[z]) < 2e-3
            assert int(m.group(6)) == zero[z]


def test_lemma_against_python():
    """`rscan lemma`: the counting lemma (E1, bad) for H = X^theta, and bad <= pi(H) * H."""
    X, theta = 20000, 0.3
    out = run("lemma", X, theta, 1)
    t = dict(kv.split("=") for kv in out.split()[1:])
    H = int(X**theta)
    assert int(t["H"]) == H
    Lmax = H.bit_length()
    least = {}
    for x in range(3, 100000, 2):
        if is_prime(x):
            for L in range(2, Lmax + 1):
                least.setdefault((L, x % (1 << L)), x)
    E1 = bad = 0
    for n in range(10, X + 1, 2):
        reps = [p for p in range(3, H + 1, 2) if 2 * p < n and is_prime(p) and is_prime(n - p)]
        if not reps:
            E1 += 1
        elif all(least[(p.bit_length(), (n - p) % (1 << p.bit_length()))] == n - p for p in reps):
            bad += 1
    assert (int(t["E1"]), int(t["bad"])) == (E1, bad)
    assert bad <= int(t["bound_piH_times_H"])
