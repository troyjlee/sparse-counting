"""Check top-degree cancellation and the readout on aligned intervals."""
from collections import Counter
from itertools import product
from math import comb, factorial, prod
from random import Random

counts = Counter()
rng = Random(34485)


def binom(v, j):
    return comb(v, j) if v >= 0 else (-1)**j * comb(-v+j-1, j)


def interval_function(s, e, left, B, p):
    # Truncated Newton polynomial, shifted to left.
    return sum(binom(s-left, j)*binom(left, e-j)
               for j in range(min(e, B)+1)) % p


def cycles(x, n):
    return [((x << i) | (x >> (n-i))) & ((1 << n)-1) for i in range(n)]


def one_layer(p):
    # Each full block has p Boolean leaves. Its top digit gets coefficient one.
    # Two different lower-digit precisions are invariant under cyclic rotations.
    # Work modulo p in the ring in which each Boolean variable squares to zero.
    size = p
    allmask = (1 << size)-1
    for r in range(30):
        a, b = {}, {}
        for j in range(1, p):
            for x in range(1, 1 << size):
                if x.bit_count() == j:
                    key = min(cycles(x, size))
                    a.setdefault(key, rng.randrange(p))
                    b.setdefault(key, rng.randrange(p))
        for j in range(1, p):
            total = sum(a[min(cycles(x, size))] * b[min(cycles(allmask ^ x, size))]
                        for x in range(1, allmask) if x.bit_count() == j)
            assert total % p == 0
            counts["transitive covers"] += comb(p, j)
        if p == 3:
            # Nine variables, three blocks. Evaluate the actual nonlinear lifts.
            # A t=1 order-3 cap is enough for the selected high digit.
            bounds = {(1, 1): rng.randrange(10), (1, 2): rng.randrange(10),
                      (p, 1): p, (p, 2): rng.randrange(p+1)}
            starts = {key: rng.randrange(-4, 3) for key in bounds}
            terms = []
            for x in range(1 << (p*p)):
                weight = x.bit_count()
                blocks = [(x >> (p*i)) & allmask for i in range(p)]
                sums = {}
                for d in (1, p):
                    for t in (1, 2):
                        vals = []
                        for block in blocks:
                            val = a[1]*block.bit_count() if t == 1 else b[1]*block.bit_count()
                            if d == p:
                                val += int(block == allmask)
                            vals.append((val+1) % p-1)
                        sums[d, t] = sum(vals) if t == 1 else sum(vals)-sums[d, 1]
                poly = [1]+[0]*(p*p)
                for key, B in bounds.items():
                    d, _ = key
                    coeffs = [interval_function(sums[key], e, starts[key], B, p)
                              for e in range(p*p//d+1)]
                    poly = [sum(coeffs[e]*poly[j-e*d] for e in range(j//d+1)) % p
                            for j in range(p*p+1)]
                terms.append((-1)**(p*p-weight) * poly[-1])
            assert sum(terms) % p == 1
            counts["two-precision evaluations"] += len(terms)


def test_readouts(p):
    for k in range(1, 4):
        q = p**k
        for offset in range(-3, 5):
            signs = [(-1)**(z % 2) for z in range(offset, offset+q)]
            lead = (-1)**k * sum(signs)
            factor = pow(factorial(p-1), k, p)
            assert lead*factor % p != 0
            assert ((-1)**k * factor) % p != 0
            counts["residue readouts"] += 1
            counts["sign readouts"] += 1
        # Product of digit indicators is exact on all tuples.
        for t in product(range(p), repeat=k):
            for s in product(range(p), repeat=k):
                assert prod(1-pow(x-y, p-1, p) for x, y in zip(t, s)) == (s == t)
                counts["indicator evaluations"] += 1


def check_leaf(p):
    for d, b in ((1, p), (p, p*p)):
        sets = {tuple(a+i*(b//d) for i,a in enumerate(choice))
                for choice in product(range(b//d), repeat=d)}
        assert len(sets) == (b//d)**d
        for offset in range(-4, 5):
            top = sum((-1)**(d-j)*comb(d,j)*binom(j+offset,d)
                      for j in range(d+1))
            assert top % p == 1
            counts["leaf shapes"] += len(sets)


if __name__ == "__main__":
    for prime in (3, 5, 7):
        one_layer(prime)
        test_readouts(prime)
        if prime < 7:
            check_leaf(prime)
    for key in sorted(counts):
        print(f"{key}: {counts[key]}")
