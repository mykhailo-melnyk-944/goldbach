"""(f) src/analysis4.py (explicit vertex a_k(n) and rule R_k) against brute force.

The brute force side is src/goldbach_ref.py (good_pairs: all p < n - a, no submask enumeration) and a
direct simulation of the rule R_k that tests every vertex it tries.
"""
import os
import re

import pytest

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))

import analysis4 as A4  # noqa: E402  (src/ is on sys.path via conftest.py)
import goldbach_ref as ref  # noqa: E402

N = 3000
ISP = ref.sieve(4 * N)
PRIMES = ref.odd_primes_upto(N, ISP)


def least_odd_prime_above(x):
    y = x + 1
    while y < 3 or y % 2 == 0 or not ISP[y]:
        y += 1
    return y


def test_ak_list_definition():
    for n in range(10, N + 1, 2):
        want = []
        for k in range(2, n.bit_length() + 1):
            a = least_odd_prime_above(n % (1 << k))
            if a > n - 5:
                break
            if not want or a != want[-1]:
                want.append(a)
        assert A4.ak_list(n) == want, n


def test_covers_matches_reference():
    for n in range(10, 1200, 2):
        for a in PRIMES:
            if a > n - 5:
                break
            assert A4.covers(n, a) == bool(ref.good_pairs(n, a, ISP)), (n, a)


def test_tries_rule_by_direct_simulation():
    for n in range(10, N + 1, 2):
        astar = ref.a_star(n, ISP, PRIMES)
        if astar is None or astar == 3:
            continue
        L = A4.ak_list(n)
        order = L + [a for a in PRIMES if a not in L and a <= n - 5]
        want = next(i for i, a in enumerate(order, 1) if ref.good_pairs(n, a, ISP))
        assert A4.tries_rule(n, astar)[0] == want, n


def test_is_prime_and_next_prime_beyond_sieve():
    big = A4.SIEVE + 1
    p = A4.next_odd_prime(big)
    assert A4.is_prime(p) and all(not A4.is_prime(x) for x in range(big + 1, p))
    assert A4.is_prime(2**61 - 1) and not A4.is_prime((2**31 - 1) * (2**61 - 1))


def test_generated_numbers_match_paper_text():
    """The macros used in Section 6 exist and have the values quoted in the note."""
    path = os.path.join(ROOT, "output", "tex", "numbers4.tex")
    if not os.path.exists(path):
        pytest.skip("run python src/analysis4.py first")
    vals = dict(re.findall(r"\\newcommand\{\\num(\w+)\}\{([^}]*)\}", open(path).read()))
    assert vals["akShareAll"] == "97.6" and vals["akShareEleven"] == "99.1" and vals["akSharePrev"] == "0.7"
    assert vals["akOosShare"] == "98.4" and vals["akOosN"] == "2844"
    assert vals["ruleMean"] == "2.13" and vals["ruleAsc"] == "3.26" and vals["ruleFallback"] == "0"
    assert vals["ruleOosMean"] == "4.1" and vals["ruleOosAsc"] == "31.6" and vals["ruleOosFallback"] == "0"
