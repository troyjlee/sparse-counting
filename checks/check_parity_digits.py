"""Check the power series and parity readout on small digit profiles."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import ceil, comb, floor
from random import Random

checks = Counter()
rng = Random(1817123)


def powers(p, bound):
    d = 1
    while d <= bound:
        yield d
        d *= p


def threshold(p, n):
    m = 1
    while m**8 < n:
        m *= p
    return m


def promote(z, p, m):
    return sum(max(d, m) * (z//d % p) for d in powers(p, z))


def evaluate(inputs, p, B):
    """Return the actual sum and its transformed value after zero padding."""
    n = len(inputs)
    k = (n-1).bit_length()
    data = inputs + [0]*((1 << k)-n)

    def node(start, j):
        if j <= B:
            return sum(data[start:start+(1 << j)])
        b = (j+1)//2
        m = threshold(p, 1 << j)
        vals = [node(i, b) for i in range(start, start+(1 << j), 1 << b)]
        total = sum(promote(z, p, m) for z in vals)
        assert total >= sum(vals) and (total-sum(vals)) % 2 == 0
        assert total % m == 0
        checks["tree nodes"] += 1
        return total

    return sum(data), node(0, k)


def check_series(vals, p, m):
    """Expand (4) by direct convolution over the field."""
    total = sum(promote(z, p, m) for z in vals)
    bound = p**3
    coeffs = [1] + [0]*bound
    for z in vals:
        for d in powers(p, bound):
            a = z//d % p
            w = max(m, d)
            if not a or w > bound:
                continue
            for i in range(bound, w-1, -1):
                coeffs[i] = sum(coeffs[i-w*t]*comb(a, t)
                                for t in range(1+min(a, i//w))) % p
    for w in powers(p, bound):
        assert coeffs[w] == total//w % p
        checks["digit coefficients"] += 1
    assert total % 2 == sum(vals) % 2
    for q in powers(p, bound):
        r = sum(d * coeffs[d] for d in powers(p, q-1))
        assert r == total % q
        checks["residue reconstructions"] += 1


def check_profiles(p):
    # Enumerate exponent choices and the maximal possible degree of the
    # binomial coefficient in each variable before summing like terms.
    for m in (p, p*p):
        ds = [1, p, p*p]*2
        for exps in product(range(p), repeat=len(ds)):
            e = sum(a*max(d, m) for a, d in zip(exps, ds))
            assert sum(a*d for a, d in zip(exps, ds)) <= e
            assert sum(exps) <= e//m
            checks["monomial profiles"] += 1


def count_law(n, p, B):
    """Histogram of (U,W) with exact multiplicities among all 4^n pairs."""
    def node(size, active):
        if size <= 1 << B:
            return Counter({(u, u): comb(active, u)*3**(active-u)
                            for u in range(active+1)})
        m = threshold(p, size)
        b = 1 << (size.bit_length()//2)
        result = Counter({(0, 0): 1})
        for start in range(0, size, b):
            child = node(b, min(b, max(0, active-start)))
            out = Counter()
            for (u, z), a in result.items():
                for (v, r), c in child.items():
                    out[u+v, z+promote(r, p, m)] += a*c
            result = out
        return result
    return node(1 << (n-1).bit_length(), n)


def check_readout(n, p, B):
    law = count_law(n, p, B)
    assert sum(law.values()) == 4**n
    nu = Fraction(sum(z*h for (u, z), h in law.items()), 4**n)
    mu = nu - Fraction(n, 4)
    for q in (p, p*p, p**3):
        radius = 3*q
        candidates = range(ceil(nu-radius), floor(nu+radius)+1)
        by_residue = [[] for _ in range(q)]
        for k in candidates:
            by_residue[k % q].append(k)
        for u, z in law:
            assert z % 2 == u % 2
            rep = z % q + q*ceil((nu-Fraction(q, 2)-z % q)/q)
            assert -q <= 2*(rep-nu) < q
            if abs(2*(z-nu)) < q:
                assert rep == z and rep % 2 == u % 2
                checks["Walsh signs"] += 1
            selected = [k for k in by_residue[z % q] if 3*abs(u+mu-k) <= q]
            assert len(selected) <= 1
            if abs(z-nu) <= radius and 3*abs(z-u-mu) < q:
                assert selected == [z]
                assert sum(k % 2 for k in selected) == u % 2
                checks["comparison readouts"] += 1
                if mu.denominator != 1:
                    checks["nonintegral shifts"] += 1
                if z != u:
                    checks["changed counts"] += 1


if __name__ == "__main__":
    for prime in (3, 5, 7):
        check_profiles(prime)
        for m in (prime, prime*prime):
            for trial in range(100):
                check_series([rng.randrange(3*prime**3) for _ in range(4)], prime, m)
        for size in (5, 8, 11, 16, 25, 36, 49):
            check_readout(size, prime, 2)
        for size in (5, 11, 64, 277, 2048, 12805, 16384):
            values = [rng.randrange(prime) for _ in range(size)]
            actual, promoted = evaluate(values, prime, 2)
            assert actual % 2 == promoted % 2
    assert checks["nonintegral shifts"] > 0 and checks["changed counts"] > 0
    for name in sorted(checks):
        print(f"{name}: {checks[name]}")
