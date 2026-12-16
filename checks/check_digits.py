"""Test digit interpolation, telescoping, masking and the sparsity estimate."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb, log2, sqrt
from random import Random

rng = Random(985019)
counts = Counter()


def coeff(n, k):
    """Coefficient [z^k](1+z)^n, also for negative n."""
    return comb(n, k) if n >= 0 else (-1)**k * comb(-n+k-1, k)


def balanced(u, p):
    return (u + p//2) % p - p//2


def digit(u, w, p):
    return balanced((u + w//2)//w, p)


def powers(p, end):
    w = 1
    while w <= end:
        yield w
        w *= p


def records(values, p):
    """Coefficients in the Newton basis on an interval, ordered by degree."""
    answer = []
    while values:
        answer.append(values[0] % p)
        values = [y-x for x, y in zip(values, values[1:])]
    return answer


def interpolation(left, width, k, p):
    # Interpolate (s choose k) by differences at left. Translate basis to 0.
    v = records([coeff(left+i, k) for i in range(width+1)], p)
    assert all(x == 0 for x in v[k+1:])
    return [sum(v[j] * coeff(-left, j-i) for j in range(i, width+1)) % p
            for i in range(min(k, width)+1)]


def times(a, b, degree, p):
    c = [0]*(degree+1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b[:degree+1-i]):
                c[i+j] = (c[i+j]+x*y) % p
    return c


def binomial(u, degree, p):
    return [coeff(u, j) % p for j in range(degree+1)]


def check_digits(p):
    for n in range(-201, 202):
        digits = [(w, digit(n, w, p)) for w in powers(p, 2*abs(n))]
        assert sum(w*y for w, y in digits) == n
        for w, x in digits:
            assert coeff(n+w//2, w) % p == x % p
            counts["balanced digits"] += 1
    for left in range(-19, 9):
        for B in range(9):
            for e in (0, 1, 2, 3, 5, 7, 9, 15, 18):
                v = interpolation(left, B, e, p)
                for s in range(left, left+B+1):
                    assert sum(x * coeff(s, i) for i, x in enumerate(v)) % p == coeff(s, e) % p
                    counts["interval coefficient evaluations"] += 1
    for k in range(21):
        for sign in (-1, 1):
            fn = [coeff(sign*balanced(i, p), k) for i in range(p)]
            assert all(x == 0 for x in records(fn, p)[k+1:])
            counts["lift degrees"] += 1


def center(n):
    return (n+2)//4


def check_telescope(p, sizes, w, precision):
    # Simulate estimates by deliberately erasing rare block values.
    n = sum(sizes)
    estimates = {}
    for i, b in enumerate(sizes):
        for d in powers(p, min(2*b, w)):
            keys = list(range(b+1))
            rng.shuffle(keys)
            for t in range(precision+1):
                budget = 4**b >> t
                v = {}
                for u in keys:
                    z = digit(u-center(b), d, p)
                    mass = comb(b, u) * 3**(b-u)
                    v[u] = z
                    if t < precision and mass <= budget:
                        v[u] = 0
                        budget -= mass
                estimates[i, d, t] = v
                assert t or all(not x for x in v.values())

    for u in product(*(range(b+1) for b in sizes)):
        constant = sum(map(center, sizes))-center(n)+w//2
        poly = binomial(constant, w, p)
        for d in powers(p, min(2*max(sizes), w)):
            for t in range(1, precision+1):
                old = [estimates.get((i, d, t-1), {}).get(s, 0) for i, s in enumerate(u)]
                new = [estimates.get((i, d, t), {}).get(s, 0) for i, s in enumerate(u)]
                shift = sum(new)-sum(old)
                if shift < 0:
                    counts["negative shifts"] += 1
                width = rng.randrange(3)
                left = shift-rng.randrange(width+1)
                budget = min(width, w//d)
                # Evaluate the lower-degree basis using the individual lifts.
                basis = [1]
                for x, y in zip(new, old):
                    basis = times(basis, binomial(x, budget, p), budget, p)
                    basis = times(basis, binomial(-y, budget, p), budget, p)
                v = [0]*(w+1)
                for e in range(w//d+1):
                    a = interpolation(left, width, e, p)
                    v[e*d] = sum(x*y for x, y in zip(a, basis)) % p
                    if e > width:
                        counts["interpolation savings"] += 1
                poly = times(poly, v, w, p)
        assert poly[w] == digit(sum(u)-center(n), w, p) % p
        counts["telescoping products"] += 1


def check_mask(p):
    q = p*p
    for n in range(2, 30):
        for u in range(n+1):
            r = (center(n) + sum(d * digit(u-center(n), d, p)
                                 for d in powers(p, q-1))) % q
            assert r == u % q
            for prog in range(q):
                terms = [j for j in range(prog, n+1, q) if j % 2]
                total = sum(int(u >= j)*int(u <= j) for j in terms if r == prog)
                assert total == (u % 2 and r == prog)
                counts["residue tests"] += 1
    for k in (1, 2, 3):
        n = 2*k
        # Compute the exact probability mass of each point in the sum
        # of two digit errors and check the second moment estimate.
        for d in powers(p, 2*k):
            weights = [Fraction(comb(k,i)*3**(k-i), 4**k) for i in range(k+1)]
            for bad in range(k+1):
                changes = [digit(i-center(k), d, p) if i == bad else 0 for i in range(k+1)]
                mean = sum(w*z for w, z in zip(weights, changes))
                var = sum(weights[i]*weights[j]*(changes[i]+changes[j]-2*mean)**2
                          for i, j in product(range(k+1), repeat=2))
                assert var <= 2*(p-1)**2*weights[bad]
                counts["block variances"] += 1


def check_charge(p):
    # Evaluate the geometric majorants on shifted grids.
    # This samples the numerical inequality, not the induction conclusion.
    for a in (1, 2, 4, 10, 40, 100, 256):
        for offset in range(8):
            mass = 0
            refined_mass = 0
            for j in range(-60, 35):
                r = (j+offset/8)*log2(p)
                for t in range(1, 80):
                    q = a+t+abs(r)+5
                    v6 = log2(t+1)/2-r
                    if v6 > 0:
                        m6 = v6 * 2**(r-t/2) * sqrt(q/(a+1))
                        bound = v6 * 2**(-v6-t/2) * sqrt((t+1)*(5+2*t+v6))
                        assert m6 <= bound + 1e-10
                        refined_mass += m6
                    v = (t-a)/8-r
                    if v <= 0:
                        continue
                    m = v * 2**(r-t/2) * sqrt(q)
                    assert m <= v * 2**(-3*t/8-a/8-v) * sqrt(5+2*(a+t)+v) + 1e-10
                    mass += m
            assert mass < 100
            assert refined_mass < 100
            counts["charge grids"] += 1
            counts["variable precision grids"] += 1


if __name__ == "__main__":
    for prime in (3, 5, 7):
        check_digits(prime)
        check_mask(prime)
        check_charge(prime)
        for blocks in ((2, 3), (3, 4, 4), (6, 7)):
            for w in powers(prime, 2*sum(blocks)):
                check_telescope(prime, blocks, w, 4)
    assert counts["negative shifts"] and counts["interpolation savings"]
    for key in sorted(counts):
        print(f"{key}: {counts[key]}")
