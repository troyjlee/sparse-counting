"""Check the counting identities, including conditioning and the residue lookup."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb
from random import Random

counts = Counter()
rng = Random(1201501)


def places(p, cap):
    d = 1
    while d <= cap:
        yield d
        d *= p


def series_digit(values, p, M, low, w):
    """Read order w by multiplying the individual univariate factors."""
    a = [1] + [0] * w
    for value in values:
        for d in places(p, min(w, value)):
            if (d < M) != low:
                continue
            e = d*M if low else d
            if e > w:
                continue
            digit = value // d % p
            old = a
            a = [sum(comb(digit, r) * old[j-e*r]
                     for r in range(min(digit, j//e)+1)) % p for j in range(w+1)]
    return a[w]


def split(rows, weights, p, M, check=False):
    values, coeffs = [], []
    for column, a in zip(zip(*rows), weights):
        rem = sum(x % M for x in column)
        pair = (sum(column)-rem, M*rem)
        values.extend(pair)
        coeffs.extend([a, a/M])
        if check:
            for low, target in enumerate(pair):
                for w in places(p, 90):
                    assert series_digit(column, p, M, low, w) == target // w % p
                    counts["series digits"] += 1
    return tuple(values), tuple(coeffs)


def tree(z, p, cutoff=2, check=False):
    n = len(z)
    assert n and n & (n-1) == 0
    if n <= cutoff:
        return (sum(z),), (Fraction(1),)
    b = 2**(n.bit_length()//2)
    children = [tree(z[i:i+b], p, cutoff, check) for i in range(0, n, b)]
    rows, weights = zip(*children)
    assert all(w == weights[0] for w in weights)
    # Exaggerate the place change to test multiple promotions on small trees.
    M = p if n <= 16 else p*p
    values, coeffs = split(rows, weights[0], p, M, check)
    assert coeffs[0] == 1
    assert sum(x*a for x, a in zip(values, coeffs)) == sum(z)
    counts["reconstructions"] += 1
    return values, coeffs


def check_coefficients(p):
    for M in (p, p*p):
        for _ in range(80):
            vals = [rng.randrange(0, p**5) for _ in range(5)]
            split([(x,) for x in vals], [Fraction(1)], p, M, True)
    for length in (4, 8, 16, 64, 256):
        for i in range(20):
            tree([rng.randrange(2) for _ in range(length)], p, check=(i < 2))


def check_degree(p):
    sizes = (4, 8)
    for n in sizes:
        outputs = [tree([(z >> i) & 1 for i in range(n)], p)[0] for z in range(1 << n)]
        for column in zip(*outputs):
            for w in places(p, n):
                # Boolean Mobius inversion computes the exact multilinear coefficients.
                a = [x // w % p for x in column]
                for i in range(n):
                    for z in range(1 << n):
                        if z & (1 << i):
                            a[z] = (a[z]-a[z ^ (1 << i)]) % p
                assert all(not c or z.bit_count() <= w for z, c in enumerate(a))
                counts["multilinear coefficients"] += len(a)


def check_conditioning():
    # Compare the probability of each specified partial bit pattern.
    for n in range(2, 38):
        for u in range(1, n):
            for a in range(1, n//2+1):
                for v in range(a+1):
                    if u < v or u-v > n-a:
                        continue
                    conditioned = Fraction(comb(n-a, u-v), comb(n, u))
                    independent = Fraction(u**v * (n-u)**(a-v), n**a)
                    ratio = conditioned / independent
                    assert ratio == Fraction(comb(n-a, u-v)*n**a,
                                             comb(n, u)*u**v*(n-u)**(a-v))
                    assert 0 < ratio <= 4
                    counts["partial patterns"] += 1


def read_integer(value, p, mean, radius):
    modulus = 1
    while modulus <= 2*radius:
        modulus *= p
    # First integer at or above the left endpoint in the given residue class.
    lo = mean-radius
    lower = -((-lo.numerator)//lo.denominator)
    candidate = lower + (value-lower) % modulus
    assert candidate % modulus == value % modulus
    if abs(value-mean) <= radius:
        assert candidate == value
    return candidate


def check_sample_lookup(p):
    n, m = 6, 2
    data = {}
    for z in product(range(2), repeat=n):
        v, a = tree(list(z) + [0, 0], p)
        data[z] = v
    means = []
    for h in range(m+1):
        pr = {z: Fraction(h**sum(z)*(m-h)**(n-sum(z)), m**n) for z in data}
        means.append([sum(mass*data[z][j] for z, mass in pr.items())
                      for j in range(len(a))])
    for z, v in data.items():
        for indices in product(range(n), repeat=m):
            actual = sum(z[i] for i in indices)
            for r in (Fraction(1, 3), Fraction(5, 2), Fraction(10)):
                q = p*p
                joint = [0]*q
                for h, center in enumerate(means):
                    if h != actual:
                        continue
                    tail = sum(a[j] * read_integer(v[j], p, center[j], r)
                               for j in range(1, len(a)))
                    if tail.denominator == 1:
                        joint[(v[0] % q + int(tail)) % q] += 1
                if all(abs(v[j]-means[actual][j]) <= r for j in range(1, len(a))):
                    assert joint == [int(j == sum(z) % q) for j in range(q)]
                    counts["joint residue lookups"] += 1
                else:
                    counts["outside test intervals"] += 1


if __name__ == "__main__":
    check_conditioning()
    for prime in (2, 3, 5, 7):
        check_coefficients(prime)
        check_degree(prime)
        check_sample_lookup(prime)
    assert counts["outside test intervals"] and counts["joint residue lookups"]
    for k in sorted(counts):
        print(f"{k}: {counts[k]}")
