"""Independent verifier of Pratt primality certificates written by src/thmcheck.c.

Certificate format (text):
    # prove N            -- a number whose primality is claimed (several lines allowed)
    N a q1 q2 ... qk     -- claim: N is prime, because the qi are primes, N - 1 is a product
                            of powers of the qi only, a^(N-1) = 1 (mod N) and
                            a^((N-1)/qi) != 1 (mod N) for every i  (Lucas-Lehmer-Pratt)
Primes below SMALL are checked by trial division.  Every qi >= SMALL must have its own
line.  Only the Python standard library is used (built-in pow), so this check is
independent of the C code that produced the certificate.

Usage:  python src/pratt_verify.py CERTFILE [CERTFILE ...]
"""
import sys

SMALL = 1_000_000


def is_prime_trial(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def verify_lines(lines):
    """Return the set of numbers proved prime; raise ValueError on any defect."""
    claims, entries = [], {}
    for raw in lines:
        line = raw.strip()
        if not line:
            continue
        if line.startswith("#"):
            parts = line[1:].split()
            if len(parts) == 2 and parts[0] == "prove":
                claims.append(int(parts[1]))
            continue
        nums = [int(t) for t in line.split()]
        if len(nums) < 3:
            raise ValueError(f"short line: {line}")
        entries[nums[0]] = (nums[1], nums[2:])

    proved = set()

    def prove(n, depth=0):
        if n in proved:
            return
        if depth > 200:
            raise ValueError("recursion too deep")
        if n < SMALL:
            if not is_prime_trial(n):
                raise ValueError(f"{n} is not prime")
            proved.add(n)
            return
        if n not in entries:
            raise ValueError(f"no certificate line for {n}")
        a, qs = entries[n]
        m = n - 1
        for q in qs:
            if q < 2 or m % q != 0:
                raise ValueError(f"{q} does not divide {n}-1")
            while m % q == 0:
                m //= q
        if m != 1:
            raise ValueError(f"listed factors do not exhaust {n}-1 (cofactor {m})")
        if pow(a, n - 1, n) != 1:
            raise ValueError(f"a^(N-1) != 1 for N={n}")
        for q in qs:
            if pow(a, (n - 1) // q, n) == 1:
                raise ValueError(f"a^((N-1)/{q}) == 1 for N={n}")
        for q in qs:
            prove(q, depth + 1)
        proved.add(n)

    if not claims:
        raise ValueError("certificate contains no '# prove N' line")
    for c in claims:
        prove(c)
    return set(claims)


def verify_file(path):
    with open(path, encoding="ascii") as f:
        return verify_lines(f.readlines())


if __name__ == "__main__":
    ok = True
    for path in sys.argv[1:]:
        try:
            claims = verify_file(path)
            print(f"{path}: OK, proved prime: " + ", ".join(str(c) for c in sorted(claims)))
        except ValueError as e:
            ok = False
            print(f"{path}: FAILED: {e}")
    sys.exit(0 if ok else 1)
