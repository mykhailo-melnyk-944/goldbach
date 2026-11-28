"""(e) src/thmcheck.c (Theorems A-C, explicit values, D(k)) against independent Python code.

The Python side uses only brute force and its own Miller-Rabin; sympy is used only as a
third opinion for large probable primes.  Pratt certificates are checked by
src/pratt_verify.py (standard library only).
"""
import os
import re
import subprocess

import pytest

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
EXE = os.path.join(ROOT, "bin", "thmcheck.exe" if os.name == "nt" else "thmcheck")

import sys

sys.path.insert(0, os.path.join(ROOT, "src"))
import pratt_verify  # noqa: E402


def run(*args, check=True):
    if not os.path.exists(EXE):
        pytest.skip("bin/thmcheck not built (see the header of src/thmcheck.c)")
    out = subprocess.run([EXE, *map(str, args)], capture_output=True, text=True)
    if check and out.returncode != 0:
        raise AssertionError(out.stderr)
    return out


# ---------------------------------------------------------------- Python side

SMALL_PRIMES = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41]


def is_prime(n: int) -> bool:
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


def odd_primes_below(x):
    return [p for p in range(3, x, 2) if is_prime(p)]


def submasks(m):
    s = m
    while True:
        yield s
        if s == 0:
            return
        s = (s - 1) & m


def covers(n, a):
    """Generic definition (no structure used): odd primes p, q, p + q = n, q > a, p submask of n-a."""
    m = n - a
    for p in submasks(m):
        if p % 2 == 1 and 3 <= p < m and is_prime(p) and is_prime(n - p):
            return True
    return False


def astar(n, amax=10**6):
    for a in range(3, min(n, amax), 2):
        if is_prime(a) and covers(n, a):
            return a
    return None


# ---------------------------------------------------------------------- tests


def test_classes_against_python():
    out = run("classes", 12).stdout
    got = {}
    for line in out.splitlines():
        t = dict(kv.split("=") for kv in line.split()[1:])
        got[int(t["L"])] = (int(t["M"]), int(t["class"]))
    primes = [p for p in range(3, 200000, 2) if is_prime(p)]
    for L in range(2, 13):
        M = 1 << L
        least = {}
        for p in primes:
            least.setdefault(p % M, p)
        assert all(r in least for r in range(1, M, 2))
        mx = max(least[r] for r in range(1, M, 2))
        cls = [r for r in range(1, M, 2) if least[r] == mx][0]
        assert got[L] == (mx, cls)


def test_smallpair_against_python():
    out = run("smallpair", 20000).stdout
    lines = out.splitlines()
    assert "exceptions: 12" in lines
    summary = [ln for ln in lines if ln.startswith("smallpair")][0]
    assert "thmA_violations=0" in summary and "no_vertex=0" in summary and "astar_gt_a=0" in summary
    rec_c = [tuple(map(int, ln.split()[1:])) for ln in lines if ln.startswith("record")]
    rec_py, best = [], 0
    for n in range(10, 20001, 2):
        a = astar(n)
        assert a is not None
        if a > best:
            best = a
            rec_py.append((n, a))
    assert rec_c == rec_py


def test_theorem_A_directly():
    """Theorem A on the least Goldbach pair, n <= 4000, written independently."""
    exc = []
    for n in range(10, 4001, 2):
        p = next(p for p in range(3, n // 2 + 1, 2) if is_prime(p) and is_prime(n - p))
        q = n - p
        M = 1 << p.bit_length()
        a = next(a for a in range(q % M, q + 1, M) if is_prime(a))
        if a == q:
            exc.append(n)
            continue
        assert ((n - a) & p) == p and q > a and covers(n, a)
    assert exc == [12]


def test_windows_records():
    out = run("windows").stdout
    rows = [dict(kv.split("=") for kv in ln.split()[1:]) for ln in out.splitlines()]
    assert len(rows) == 9
    for r in rows:
        n, w, d = int(r["n"]), int(r["w"]), int(r["d"])
        nu = (w & -w).bit_length() - 1
        assert n == w + d and bin(w).count("1") <= 3 and 0 < d < 2**nu and d % 2 == 0
        cnt = sum(1 for u in submasks(w) for rr in range(1, d, 2)
                  if is_prime(u + rr) and is_prime(n - u - rr) and n - u - rr >= 3)
        assert cnt == 0 == int(r["goldbach_pairs_in_windows"])
        assert int(r["least_prime_above_d"]) == int(r["table_astar"])


@pytest.mark.parametrize("k,d,expect", [(9, 44, 47), (14, 118, 127), (5, 6, 7), (34, 340, 347)])
def test_explicit_against_python(k, d, expect):
    out = run("explicit", k, d).stdout
    w = [ln for ln in out.splitlines() if ln.startswith("witness")][0]
    t = dict(kv.split("=") for kv in w.split()[1:])
    n = 2**k + d
    a1, p, q = int(t["a1"]), int(t["p"]), int(t["q"])
    assert a1 == expect and p + q == n and q > a1 and ((n - a1) & p) == p
    assert is_prime(p) and is_prime(q)
    assert "unresolved=0" in out
    # no odd prime a <= d covers n (generic search), and a1 does
    assert not any(covers(n, a) for a in odd_primes_below(d + 1))
    if n < 10**6:
        assert astar(n) == expect


def test_family_against_python():
    out = run("family", 44, 9, 72, 600).stdout
    assert "lcm_of_orders=72" in out and "least_possible_L=72" in out
    used = out.split("divisors used:")[1].splitlines()[0]
    assert sorted(int(x) for x in re.findall(r"(\d+)\(ord", used)) == [3, 5, 7, 13, 17, 19]
    for k in range(9, 601, 72):
        n = 2**k + 44
        for pi in odd_primes_below(44):
            assert any((n - pi) % l == 0 and n - pi > l for l in (3, 5, 7, 13, 17, 19))
    out6 = run("family", 6, 5, 4, 101).stdout
    assert "failures=0" in out6
    for k in range(5, 102, 4):
        assert (2**k + 3) % 5 == 0 and (2**k + 1) % 3 == 0


def D_python(k, dmax):
    best = 0
    for d in range(2, min(dmax, 2**k - 2) + 1, 2):
        if all(not is_prime(2**k + d - pi) for pi in odd_primes_below(d)):
            best = d
    return best


def test_dk_against_python():
    out = run("dk", 22, 27, 2000).stdout
    got = {int(ln.split()[1][2:]): int(ln.split()[2][2:]) for ln in out.splitlines()}
    for k in range(22, 28):
        assert got[k] == D_python(k, 2000)
    for ln in out.splitlines():
        t = dict(kv.split("=") for kv in ln.split()[1:])
        assert t["check_pi"] == t["proved_composite"]


def test_cases_against_python():
    out = run("cases", 24, 3, 40).stdout
    assert "cases_summary cases=33 ok=33" in out
    for ln in out.splitlines():
        if not ln.startswith("case "):
            continue
        t = dict(kv.split("=") for kv in ln.split()[1:])
        d, k = int(t["d"]), int(t["k"])
        n = 2**k + d
        a1 = int(t["a1"])
        assert all(not is_prime(n - pi) for pi in odd_primes_below(d))
        assert not any(covers(n, a) for a in odd_primes_below(d + 1))
        p = int(t["p"])
        assert is_prime(p) and is_prime(n - p) and n - p > a1 and ((n - a1) & p) == p


def test_pratt_certificates(tmp_path):
    m107 = 2**107 - 1
    out = run("pratt", m107).stdout
    cert = tmp_path / "c.txt"
    cert.write_text(out, encoding="ascii")
    assert pratt_verify.verify_file(cert) == {m107}
    bad = run("pratt", (2**61 - 1) * (2**31 - 1), check=False)
    assert bad.returncode != 0
    lines = out.splitlines()
    tampered = [lines[0]] + [" ".join([ln.split()[0], "4"] + ln.split()[2:]) for ln in lines[1:]]
    with pytest.raises(ValueError):
        pratt_verify.verify_lines(tampered)


@pytest.mark.parametrize("k,d,a1", [(34, 340, 347), (44, 586, 587), (59, 998, 1009), (80, 2230, 2237),
                                    (92, 3010, 3011)])
def test_saved_witness_certificates(k, d, a1):
    path = os.path.join(ROOT, "data", "thm", f"pratt_2p{k}_plus_{d}.txt")
    if not os.path.exists(path):
        pytest.skip("certificate not generated yet")
    proved = pratt_verify.verify_file(path)
    n = 2**k + d
    p = min(proved)
    q = n - p
    assert proved == {p, q} and q > a1 and ((n - a1) & p) == p


def test_prp_against_sympy():
    sympy = pytest.importorskip("sympy")
    out = run("prp", 100, 1, 1500).stdout
    got = [int(x) for x in out.split()]
    assert got == [c for c in range(1, 1501) if sympy.isprime(2**100 + c)]
