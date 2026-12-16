"""Test digit masks, shifted comparisons and mixed differences for majority."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb, prod
from random import Random

rng = Random(31747)
counts = Counter()


def check_masks():
    for k in range(5):
        q = 3**k
        for u in range(120):
            trits = [comb(u, 3**i) % 3 for i in range(k)]
            for residue in range(q):
                mask = prod(1-(v-(residue//3**i) % 3)**2 for i, v in enumerate(trits))
                assert mask % 3 == (u % q == residue)
                counts["digit masks"] += 1

    for n in range(1, 33):
        for q in (1, 3, 9, 27):
            for u in range(n+1):
                # Allow arbitrary outputs outside the surviving residue.
                out = [int(u == j) if u % q == j % q else rng.randrange(3)
                       for j in range(n+1)]
                v = sum(out[j] for j in range(1, n+1, 2) if j % q == u % q)
                assert (1-2*v) % 3 == (-1)**u % 3
                counts["residue filters"] += 1
            pmf = [comb(n, j)*3**(n-j) for j in range(n+1)]
            for j in range(n+1):
                total = 0
                for i in range(j, n+1, q):
                    total += (-1)**i*pmf[i]
                    assert abs(total) <= 2*max(pmf)
                    counts["alternating intervals"] += 1


def min_common(family, size):
    sets = family
    for _ in range(1, size):
        sets = {v & s for v in sets for s in family}
    return min(v.bit_count() for v in sets)


def shifted(family, n):
    while True:
        old = family
        for i in range(n):
            for j in range(i+1, n):
                a, b = 1 << i, 1 << j
                family = {v ^ a ^ b if (v & a == 0 and v & b and
                                         v ^ a ^ b not in family) else v
                          for v in family}
        if old == family:
            return family


def check_shift(family, n):
    final = shifted(family, n)
    assert Counter(v.bit_count() for v in final) == Counter(v.bit_count() for v in family)
    for length in (2, 3, 4):
        t = min_common(family, length)
        assert min_common(final, length) >= t
        if t > 0:
            for v in final:
                assert any(length*(v & ((1 << r)-1)).bit_count() >= (length-1)*r+t
                           for r in range(t, n+1))
                counts["prefix checks"] += 1
        counts["shift families and lengths"] += 1


def check_families():
    for n in range(1, 4):
        for bits in range(1, 1 << (1 << n)):
            check_shift({i for i in range(1 << n) if bits >> i & 1}, n)
    for n in range(4, 8):
        for _ in range(100):
            shared = rng.randrange(1 << n)
            family = {shared | rng.randrange(1 << n) for _ in range(rng.randrange(1, 13))}
            check_shift(family, n)


def check_derivatives(n, d):
    vectors = list(product(range(3), repeat=n))
    poly = {}
    for exps in product(range(3), repeat=n):
        if sum(exps) <= d:
            poly[exps] = rng.randrange(3)
    values = {x: sum(a*prod(v**e for v, e in zip(x, exps))
                     for exps, a in poly.items()) % 3 for x in vectors}

    def difference(hs, shift):
        val = 0
        for bits in product((0, 1), repeat=d):
            z = tuple((shift[j]+sum(v[j]*e for v, e in zip(hs, bits))) % 3
                      for j in range(n))
            val += (-1)**(d-sum(bits))*values[z]
        return val % 3

    # Each base noise coordinate replaces by a uniform value with
    # probability 1/2. The difference of two draws has rate 3/4.
    zero = (0,)*n
    derivatives = {}
    weights = {}
    for hs in product(vectors, repeat=d):
        derivatives[hs] = v = difference(hs, zero)
        assert v == difference(hs, rng.choice(vectors))
        weights[hs] = prod(2 if z == 0 else 1 for h in hs for z in h)
        counts["mixed differences"] += 1
    masses = [sum(weights[hs] for hs, val in derivatives.items() if val == v)
              for v in range(3)]
    assert masses[1] == masses[2]
    noisy_bias = Fraction(masses[0]-masses[1], sum(masses))

    masks = list(range(1 << n))
    spaces = {s: [x for x in vectors if all((s >> j) & 1 or x[j] == 0
                                           for j in range(n))] for s in masks}
    restricted = {}
    average = 0
    for ss in product(masks, repeat=d):
        vals = Counter(derivatives[hs] for hs in product(*(spaces[s] for s in ss)))
        assert vals[1] == vals[2]
        restricted[ss] = v = Fraction(vals[0]-vals[1], sum(vals.values()))
        assert 0 <= v <= 1
        average += v*Fraction(3**sum(s.bit_count() for s in ss), 4**(n*d))
    assert average == noisy_bias
    counts["restriction averages"] += 1

    for rest in product(masks, repeat=d-1):
        for s, t in product(masks, repeat=2):
            z = restricted[(s | t,)+rest]
            assert restricted[(s,)+rest]*restricted[(t,)+rest] <= z <= restricted[(s,)+rest]
            counts["bias products"] += 1

    for x in vectors:
        masses = [0]*3
        for z in vectors:
            v = values[tuple((a+b) % 3 for a, b in zip(x, z))]
            masses[v] += prod(2**d+2 if t == 0 else 2**d-1 for t in z)
        a, b, c = masses
        sq = Fraction(a*a+b*b+c*c-a*b-a*c-b*c, (a+b+c)**2)
        assert sq**(2**(d-1)) <= noisy_bias
        counts["box inequalities"] += 1


if __name__ == "__main__":
    check_masks()
    check_families()
    for n, d in ((2, 2), (2, 3), (3, 2)):
        for _ in range(15):
            check_derivatives(n, d)
    for name in sorted(counts):
        print(f"{name}: {counts[name]}")
