"""Compare the signed coefficient algorithm with direct matrix multiplication.

Use integer coefficients when modulus is None. Otherwise reduce after
each transform and convolution, including over rings with zero divisors.
"""

from itertools import product
from math import comb
from random import Random


# Each triple (i, k, s) contributes s*x^k times input i.
# Cell order (00,01,10,11), output order (hole,00,01,10,11).
U = [
    [(2, 0, 1), (3, 0, 1)],
    [(2, 0, 1), (0, 2, 1)],
    [(3, 0, 1)],
    [(2, 0, 1), (1, 1, -1)],
    [(3, 0, 1), (1, 1, 1)],
]
V = [
    [(0, 0, 1), (1, 0, 1)],
    [(0, 0, 1)],
    [(0, 0, 1), (2, 1, -1)],
    [(1, 0, 1)],
    [(1, 0, 1), (2, 1, 1)],
]
D = [
    [(0, 0, -1)] + [(i, 0, 1) for i in range(1, 5)],
    [(1, 2, 1)], [(3, 2, 1)], [(2, 2, 1)], [(4, 2, 1)],
]


def pair(a, b, width):
    return [[(i*width + j, k + l, s*t)
             for i, k, s in u for j, l, t in v]
            for u in a for v in b]


def reduced(value, modulus):
    return value if modulus is None else value % modulus


def sweep(rows, n, m, values, modulus):
    size = 4*m + 1
    for step in range(m):
        stride = n**(m - 1 - step)
        output = []
        for base in range(0, len(values), n*stride):
            for row in rows:
                for p in range(base, base + stride):
                    value = [0]*size
                    for i, shift, sign in row:
                        poly = values[p + i*stride]
                        for j in range(size - shift):
                            value[j + shift] += sign * poly[j]
                    output.append([reduced(v, modulus) for v in value])
        values = output
    return values


def kernel(m, a, b, modulus=None):
    def lift(data):
        return [[reduced(x, modulus)] + [0]*(4*m) for x in data]

    x = sweep(pair(U, V, 4), 16, m, lift(a), modulus)
    y = sweep(pair(V, U, 4), 16, m, lift(b), modulus)
    products = [[reduced(sum(u[i]*v[t-i] for i in range(t+1)), modulus)
                 for t in range(4*m+1)] for u, v in zip(x, y)]
    w = sweep(pair(D, D, 5), 25, m, products, modulus)
    assert all(not any(v[:-1]) for v in w)
    return [v[-1] for v in w]


def bit(v, i):
    return (v >> i) & 1


def route(z):
    # z=0 gives a dot product. The other outputs pick one input each.
    if not z:
        return [(0, 0), (1, 2)]
    i, j = divmod(z-1, 2)
    return [(2+i, j)]


def check_basis():
    for a, b in product(range(16), repeat=2):
        x, y = [0]*16, [0]*16
        x[a] = y[b] = 1
        result = kernel(1, x, y)
        for i, j in product(range(5), repeat=2):
            expected = sum(a == 4*u + w and b == 4*v + z
                           for u, v in route(i) for z, w in route(j))
            assert result[5*i+j] == expected
    print("Integer paired bilinear coefficients checked:", 16*16*25)


def cube(t):
    x = t
    while x:
        yield x
        x = (x-1) & t
    yield 0


def label(rows, x):
    return sum(((r & x).bit_count() % 2) << i for i, r in enumerate(rows))


def greedy(m, family, n):
    rows = []
    kernels = [list(cube(t)) for t in family]
    for _ in range(n):
        def score(a):
            return sum((x & a).bit_count() % 2 == 0 for s in kernels for x in s)

        a = min(range(1 << m), key=score)
        rows.append(a)
        kernels = [[x for x in s if (a & x).bit_count() % 2 == 0] for s in kernels]
    return rows


def covers(rows, t):
    return len({label(rows, x) for x in cube(t)}) == 2**len(rows)


def projections(m, t, r, c):
    full = (1 << m) - 1
    sets = [i for i in range(1 << m) if i.bit_count() == t]
    p = greedy(m, sets, r)
    first = [s for s in sets if covers(p, s)]
    q = greedy(m, [full ^ s for s in first], c)
    second = [s for s in first if covers(q, full ^ s)]
    if r < t and c < m-t:
        assert len(first)*2 >= len(sets) and len(second)*2 >= len(first)
    return p, q, second


def index(digits, base):
    number = 0
    for digit in digits:
        number = base*number + digit
    return number


def check_dense(m, t, r, c, rng, modulus):
    # Use small shapes with nonempty inner and outer labels. Run the
    # same algorithm with less slack than the asymptotic choice needs.
    p, q, retained = projections(m, t, r, c)
    full = (1 << m) - 1
    patterns = [(s, tag) for s in retained for tag in cube(full ^ s)]
    edges = list(product(patterns, range(1 << c)))
    mid = list(product(range(1 << r), repeat=2))
    assert len(edges) >= 2
    a = {(i, k): rng.randrange(-8, 9) for i in edges for k in mid}
    b = {(k, j): rng.randrange(-8, 9) for j in edges for k in mid}
    x, y = [0]*16**m, [0]*16**m
    addresses = {}
    for pat in patterns:
        s, tag = pat
        ks = {label(p, v): v for v in cube(s)}
        addresses[pat] = {label(q, v): v for v in cube(full ^ s)}
        for alpha, k in ks.items():
            row = [bit(k, i) if bit(s, i) else 2 + bit(tag, i) for i in range(m)]
            for u, l in product(range(1 << m), repeat=2):
                other = [2*bit(u, i) + bit(l, i) for i in range(m)]
                edge = pat, label(q, l)
                gamma = label(p, u)
                x[index((4*i+j for i, j in zip(row, other)), 16)] = a[edge, (alpha, gamma)]
                y[index((4*j+i for i, j in zip(row, other)), 16)] = b[(gamma, alpha), edge]
    result = kernel(m, x, y, modulus)

    def word(pat, outer):
        s, tag = pat
        j = addresses[pat][outer]
        return [0 if bit(s, i) else 1 + 2*bit(tag, i) + bit(j, i) for i in range(m)]

    for i, j in product(edges, repeat=2):
        left, right = word(i[0], j[1]), word(j[0], i[1])
        pos = index((5*u+v for u, v in zip(left, right)), 25)
        assert result[pos] == reduced(sum(a[i, k]*b[k, j] for k in mid), modulus)
    return len(edges)**2


if __name__ == "__main__":
    check_basis()
    rng = Random(20261216)
    tests = [(2, 1, 1, 1), (3, 1, 1, 1), (3, 2, 1, 1), (3, 2, 2, 1)]
    for modulus in (None, 2, 6, 1):
        count = sum(check_dense(*x, rng, modulus) for x in tests)
        ring = "Z" if modulus is None else f"Z/{modulus}Z"
        print(f"Dense entries checked over {ring}: {count}")
    for t in (1, 2):
        m = 5*t
        p, q, good = projections(m, t, t-1, 4*t-1)
        side = len(good)*2**(m-t)*2**len(q)
        assert 4*len(good) >= comb(m, t)
        assert 5**m <= 8*(m+1)*side
        print(f"m={m}, retained {len(good)}/{comb(m, t)} supports, side {side}")
    assert 3125**43 <= 4**250
