"""Check restriction bounds, majority and the Fourier reduction on small inputs."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import comb, prod
from random import Random


rng = Random(4197)
counts = Counter()


def binom(x, j):
    return comb(x, j) if x >= 0 else (-1)**j * comb(j-1-x, j)


def rank_mod_p(rows, p):
    pivots = {}
    for row in rows:
        for j in range(len(row)):
            if row[j] % p:
                if j not in pivots:
                    inv = pow(row[j], -1, p)
                    pivots[j] = [v*inv % p for v in row]
                    break
                row = [(x-row[j]*y) % p for x, y in zip(row, pivots[j])]
    return len(pivots)


def cumulative_shell_bound(lengths, p, h):
    """Number of points in the lower-bound shells, computed by weighted sums."""
    sums = Counter({0: 1})
    for r in lengths:
        nxt = Counter()
        for k, v in sums.items():
            for j in range(r):
                nxt[j+k] += v
        sums = nxt
    D = max(sums)
    order = sorted(range(D+1), key=lambda j: (abs(2*j-D), j))
    tails = sum(sums[x] for x in order[h:])
    shells = sum(sums[x] for i, x in enumerate(order) if i % (p*h) >= h)
    ranks = sum((sums[i]-sums[i-1])*sum(binom(j, h) % p != 0 for j in range(D-2*i+1))
                for i in range(D//2+1))
    assert (p-1)*tails <= p*shells and ranks == shells <= tails
    counts["shell formulas"] += 1
    return shells, tails


def values(z, exponents, p):
    return prod(binom(x, j) for x, j in zip(z, exponents)) % p


def check_grid(lengths, p, h):
    points = list(product(*(range(r) for r in lengths)))
    N = len(points)
    D = sum(lengths)-len(lengths)
    levels = defaultdict(list)
    for x in points:
        levels[sum(x)].append(x)
    shells, tails = cumulative_shell_bound(lengths, p, h)
    # Formula (2) is the transposed coefficient-of-translation matrix.
    lower = sum(rank_mod_p([[values(v, u, p) for u in levels[j]]
                             for v in levels[j+h]], p) for j in range(D-h+1))
    assert lower >= shells
    counts["graded rank comparisons"] += 1
    a = (D-h+1)//2
    basis = [q for q in points if sum(q) < h]
    evals = [[values(z, q, p) for q in basis] for z in points]
    for c in (-17, -1, 0, 3, 11):
        target = [binom(c+sum(x), h) % p for x in points]
        coeff = [(binom(c, h-sum(q))-binom(-a, h-sum(q))) % p for q in basis]
        errors = [(y-sum(v*b for v, b in zip(row, coeff))) % p
                  for row, y in zip(evals, target)]
        assert errors == [binom(sum(x)-a, h) % p for x in points]
        nerr = sum(e != 0 for e in errors)
        assert lower <= nerr <= tails
        counts["translated predictions"] += N
        vectors = (product(range(p), repeat=len(basis)) if p**len(basis) <= 200
                   else ([rng.randrange(p) for _ in basis] for _ in range(15)))
        for coeff in vectors:
            nerr = sum((y-sum(v*b for v, b in zip(row, coeff))) % p != 0
                       for row, y in zip(evals, target))
            assert nerr >= lower
            counts["lower-degree predictors"] += 1


def centered(x, q):
    return (x+q//2) % q - q//2


def check_block(p, b, d, s):
    L = p**s
    mass = defaultdict(lambda: [0]*L)
    for u in range(b+1):
        z = u-(b+2)//4
        r = centered(z, d)
        v = centered((z-r)//d, L) + L//2
        q = (z-r-d*(v-L//2))//(L*d)
        assert r+d*(v-L//2)+L*d*q == z
        for j in range(s):
            e = d*p**j
            assert centered((z+e//2)//e, p) == v//p**j % p - p//2
        mass[r, q][v] += comb(b, u)*3**(b-u)
        counts["digit exposures"] += 1
    total = 4**b
    uniform = sum(L*min(row) for row in mass.values())
    assert (total-uniform)**2*b <= (4*L*d*total)**2
    counts["uniform mixture bounds"] += 1
    # Test (6) for two iid blocks. For h=1 the predictor may depend on all
    # outside digits and a best constant can be selected for each pair.
    theta = Fraction(uniform, total)
    bound = sum(comb(2, m)*theta**m*(1-theta)**(2-m)
                *cumulative_shell_bound([L]*m, p, 1)[0]/L**m for m in range(3))
    miss = 0
    for a, b0 in product(mass.values(), repeat=2):
        out = [0]*p
        for j, x in enumerate(a):
            for k, y in enumerate(b0):
                out[(j+k) % p] += x*y
        miss += sum(out)-max(out)
    assert Fraction(miss, total**2) >= bound
    counts["out-of-window predictors"] += 1


def check_majority(p):
    # Exhaust all coefficients at the smallest dimensions, random ones higher.
    for m in range(2, 9):
        points = list(product(range(2), repeat=m))
        t = (m+1)//2
        for h in range(1, t+1):
            basis = [v for v in points if sum(v) < h]
            masks = [[i for i, v in enumerate(basis) if all(x >= y for x, y in zip(z, v))]
                     for z in points]
            minimum = sum(comb(m, j) for j in range(t-h+1))
            tests = (product(range(p), repeat=len(basis)) if p**len(basis) <= 1024
                     else ([rng.randrange(p) for _ in basis] for _ in range(30)))
            for row in tests:
                nerr = sum((sum(row[i] for i in mask) % p != (sum(z) >= t))
                           for z, mask in zip(points, masks))
                assert nerr >= minimum
                counts["majority degree tests"] += 1
    for m in range(2, 22, 2):
        for h in range(1, 2*m+1):
            assert comb(3*m//2, h)*4**h <= comb(2*m, h)*3**h
            counts["majority restriction probabilities"] += 1


def check_invalid_votes(p):
    for size in (3, 5):
        winners = [row for row in product(range(2), repeat=size) if sum(row) > size//2]
        for votes in product(range(p), repeat=size):
            good = [b for b in (0, 1) if 2*votes.count(b) > size]
            if not good:
                continue
            value = sum(prod(v if bit else 1-v for v, bit in zip(votes, row))
                        for row in winners)
            assert value % p == good[0]
            counts["majority interpolations"] += 1


def field_mul(x, y, p):
    # Field of four elements encoded by powers of alpha with alpha^2=alpha+1.
    if p != 2:
        return x*y % p
    if not x or not y:
        return 0
    return ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))[x][y]


def check_fourier(p, ell, r):
    zeta = (1, 2, 3) if p == 2 else (1, p-1)
    for i, j in product(range(ell), repeat=2):
        assert field_mul(zeta[i], zeta[j], p) == zeta[(i+j) % ell]
    words = list(product(range(ell), repeat=r))
    length = r*(ell-1)**2
    for x, y in product(words, repeat=2):
        U = sum(a*b for a, b in zip(x, y))
        pairs = [(int(u >= a), int(v >= b)) for u, v in zip(x, y)
                 for a, b in product(range(1, ell), repeat=2)]
        assert U == sum(u*v for u, v in pairs)
        rank_bits = sum(int(u*v % ell >= j) for u, v in zip(x, y) for j in range(1, ell))
        assert zeta[rank_bits % ell] == zeta[U % ell]
        xor_score = sum(u+v+1-(u ^ v) for u, v in pairs)
        for n in (32*r, 32*r+1):
            t = (n+1)//2
            for j in range(length+1):
                assert 0 <= t-j <= n-length
                assert 0 <= t-length-2*j <= n-3*length
                assert (U+t-j >= t) == (U >= j)
                assert (xor_score+t-length-2*j >= t) == (U >= j)
                counts["padded comparisons"] += 2
        for q in (p, p*p):
            value = 0
            for j in range(length+1):
                if U % q != j % q:
                    # Introduce arbitrary field errors at masked comparisons.
                    difference = rng.randrange(4 if p == 2 else p)
                else:
                    difference = int(U >= j)-int(U >= j+1)
                term = field_mul(zeta[j % ell], difference, p) if U % q == j % q else 0
                value = value ^ term if p == 2 else (value+term) % p
            assert value == zeta[U % ell]
            counts["filtered Fourier entries"] += 1



def check_group_test():
    d = 3
    words = list(product(range(2), repeat=d))
    for t in range(d+1):
        def near(x, y):
            return int(sum(a != b for a, b in zip(x, y)) <= t)
        # Exact multilinear polynomial of the Boolean threshold.
        active = [size for size in range(d+1)
                  if sum(comb(size, j) for j in range(min(t, size)+1)) % 2]
        features = [(tuple(i for i, a in enumerate(assign) if a == 1),
                     tuple(i for i, a in enumerate(assign) if a == 2))
                    for assign in product(range(3), repeat=d)
                    if sum(a != 0 for a in assign) in active]
        left = {x: [prod(x[i] for i in u) for u, v in features] for x in words}
        right = {y: [prod(y[i] for i in v) for u, v in features] for y in words}
        for group in product(words, repeat=2):
            hits = Counter()
            for xi in product(range(2), repeat=len(group)):
                grouped = [sum(a*right[y][j] for a, y in zip(xi, group)) % 2
                           for j in range(len(features))]
                for x in words:
                    val = sum(a*b for a, b in zip(left[x], grouped)) % 2
                    assert val == sum(a*near(x, y) for a, y in zip(xi, group)) % 2
                    hits[x] += val
                    counts["grouped feature evaluations"] += 1
            for x in words:
                assert hits[x] == (2 if any(near(x, y) for y in group) else 0)
                counts["grouped hit probabilities"] += 1



if __name__ == "__main__":
    check_group_test()
    for prime in (2, 3, 5):
        check_majority(prime)
        check_invalid_votes(prime)
        for length in range(1, 4):
            check_fourier(prime, 3 if prime == 2 else 2, length)
        for sizes in ((1,), (2, 2), (2,)*6, (3, 4), (2, 3, 5), (4, 4, 4), (7, 8)):
            for power in (1, prime, prime**2):
                check_grid(sizes, prime, power)
    for prime in (3, 5):
        for n in (5, 23, 128, 256):
            for place, width in ((1, 1), (1, 2), (prime, 1)):
                check_block(prime, n, place, width)
    for name in sorted(counts):
        print(f"{name}: {counts[name]}")
