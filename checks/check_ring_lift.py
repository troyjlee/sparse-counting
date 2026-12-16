"""Finite checks for the integral versions of the interpolation and tree identities.

Only the Python standard library is needed. A modulus of zero means Z.
"""

from functools import reduce
from itertools import combinations, product
from math import log
from random import Random


class PowerRoots:
    """Elements in (Z/modulus)[t]/Phi_q for q a power of 2 or 3.

    We use q slots for cyclic convolution and zero the last q/p slots
    by subtracting multiples of 1 + t^(q/p) + ... + t^((p-1)q/p).
    """

    def __init__(self, q, modulus=0):
        self.q = q
        self.modulus = modulus
        p = 2 if q % 2 == 0 else 3
        n = q
        while n > 1 and n % p == 0:
            n //= p
        assert q >= 2 and n == 1
        self.h = q // p
        self.zero = (0,) * q
        self.one = self.base(1)

    def normalize(self, a):
        q, h = self.q, self.h
        for j in range(q - h, q):
            v = a[j]
            for i in range(j, -1, -h):
                a[i] -= v
        return tuple(x % self.modulus for x in a) if self.modulus else tuple(a)

    def base(self, v):
        return self.normalize([v] + [0] * (self.q - 1))

    def power(self, i):
        a = [0] * self.q
        a[i % self.q] = 1
        return self.normalize(a)

    def add(self, a, b):
        return self.normalize([x + y for x, y in zip(a, b)])

    def sub(self, a, b):
        return self.normalize([x - y for x, y in zip(a, b)])

    def mul(self, a, b):
        c = [0] * self.q
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                c[(i + j) % self.q] += x * y
        return self.normalize(c)

    def total(self, items):
        return reduce(self.add, items, self.zero)

    def interp(self, indices):
        """Coefficient vector L_s for each selected index s, with no inversions."""
        S = set(indices)
        assert len(indices) == len(S) and S <= set(range(self.q))
        out = {}
        for i in indices:
            s = self.power(i)
            c = s
            for j in set(range(self.q)) - S:
                c = self.mul(c, self.sub(s, self.power(j)))
            f = [c]
            for j in S - {i}:
                g = [self.zero] * (len(f) + 1)
                for k, a in enumerate(f):
                    g[k] = self.sub(g[k], self.mul(a, self.power(j)))
                    g[k + 1] = self.add(g[k + 1], a)
                f = g
            out[i] = f
        return out


def check_interpolation():
    checks = 0
    for q in (2, 3, 4, 8, 9):
        a = PowerRoots(q)
        for r in range(1, q + 1):
            # Exhaust all subsets for small q. Include nonsuccessive points.
            for indices in combinations(range(q), r):
                if q > 4 and indices[0] != 0:
                    continue
                table = a.interp(indices)
                for i, j in product(range(r), repeat=2):
                    got = a.total(a.mul(table[s][j], a.power(i * s)) for s in indices)
                    assert got == a.base(q if i == j else 0)
                    checks += 1
    print(f"Scaled interpolation matrix entries checked over Z: {checks}")


def separated(x, y, q, modulus):
    """Two digits with B=T=2 and three sectors sharing the x coordinate.

    At each parameter evaluation use exactly 3^2 scalar products per sector.
    The assembly has two interpolation axes and one parameter sum.
    """
    a = PowerRoots(q, modulus)
    labels = [(0, 0), (0, 1), (1, 0)]
    digits = list(product(range(2), repeat=2))
    points = list(product(range(3), repeat=2))
    table = a.interp([0, 1, 2])
    dot = lambda x, y: x[0] * y[0] + x[1] * y[1]
    out = {}
    for b in labels:
        for j in digits:
            out[b, j] = a.zero
        for k in range(q):
            z = {}
            for t in points:
                left = a.total(
                    a.mul(a.base(x[i]), a.power(k * dot(i, i) + dot(i, t)))
                    for i in labels
                )
                right = a.total(
                    a.mul(a.base(y[b, j]), a.power(k * (dot(b, b) + 2 * dot(b, j)) + dot(j, t)))
                    for j in digits
                )
                z[t] = a.mul(left, right)
            for j in digits:
                v = (b[0] + j[0], b[1] + j[1])
                val = a.total(a.mul(z[t], a.mul(table[t[0]][v[0]], table[t[1]][v[1]]))
                              for t in points)
                out[b, j] = a.add(out[b, j], a.mul(a.power(-2 * k * dot(b, v)), val))
    for (b, j), val in out.items():
        assert val == a.base(q ** 3 * x[b] * y[b, j])
    return {k: v[0] for k, v in out.items()}


def check_bezout():
    rng = Random(379)
    labels = [(0, 0), (0, 1), (1, 0)]
    for modulus in (0, 1, 2, 3, 4, 6, 9, 12, 25):
        x = {i: rng.randint(-100, 100) for i in labels}
        y = {(b, j): rng.randint(-100, 100)
             for b in labels for j in product(range(2), repeat=2)}
        f = separated(x, y, 4, modulus)
        g = separated(x, y, 3, modulus)
        # -8 * 4^3 + 19 * 3^3 = 1.
        for b, j in y:
            diff = -8 * f[b, j] + 19 * g[b, j] - x[b] * y[b, j]
            assert (diff % modulus if modulus else diff) == 0
        print(f"Two-digit separation and Bezout for modulus {modulus}: {len(y)} entries")


def tiny_products(x, y, q):
    """Test a three-sector polynomial product for M=3, t=1, B=T=2, q=3 or 4.

    Compute three independent products of shape 4 by 2 by 4. Each
    sector uses a different one of the three X digits as inner index.
    """
    r = PowerRoots(q)
    labels = [(0, 0), (0, 1), (1, 0)]
    digits = list(product(range(2), repeat=2))
    points = list(product(range(3), repeat=2))
    words = list(product((1, 2), repeat=3))
    table = r.interp([0, 1, 2])

    def dot(i, j):
        return i[0] * j[0] + i[1] * j[1]

    def row(i, w):
        return tuple(w[k] for k in range(3) if k != i)

    def scale(coeff, z):
        return r.mul(r.base(coeff), z)

    out = {(i, a, j): r.zero for i in range(3)
           for a in product((1, 2), repeat=2) for j in digits}
    products = 0
    for k, t in product(range(q), points):
        # Interpolate digit axes on the fly. The input restrictions retain
        # all eight X words and the six Y words of Hamming weight one.
        xx = {w: r.total(scale(x[i, row(i, w), w[i]], r.power(k * dot(b, b) + dot(b, t)))
                         for i, b in enumerate(labels)) for w in words}
        yy = {(i, a): r.total(scale(y[i, a, j],
                                    r.power(k * (dot(b, b) + 2 * dot(b, j)) + dot(j, t)))
                              for j in digits)
              for i, b in enumerate(labels) for a in (1, 2)}

        # Tensor the three rank-one terms in this small example.
        zz = {(i, a): r.zero for i in range(3) for a in product((1, 2), repeat=2)}
        for p in product(range(3), repeat=3):
            left = r.total(xx[w] for w in words
                           if all(not a or a == u for a, u in zip(p, w)))
            left = scale((-1) ** p.count(0), left)
            right = r.total(yy[i, a] for i, a in enumerate(p) if a)
            value = r.mul(left, right)
            products += 1
            for i in range(3):
                a = row(i, p)
                if all(a):
                    zz[i, a] = r.add(zz[i, a], value)

        # Recover the twelve retained Z words, each with four columns.
        for (i, a), value in zz.items():
            b = labels[i]
            for j in digits:
                v = (b[0] + j[0], b[1] + j[1])
                c = r.mul(table[t[0]][v[0]], table[t[1]][v[1]])
                c = r.mul(c, r.power(-2 * k * dot(b, v)))
                out[i, a, j] = r.add(out[i, a, j], r.mul(c, value))

    assert products == q * 27 * 9
    expected = {(i, a, j): sum(x[i, a, l] * y[i, l, j] for l in (1, 2))
                for i, a, j in out}
    for key in out:
        assert out[key] == r.base(q ** 3 * expected[key])
    return {key: val[0] for key, val in out.items()}, expected


def check_tiny_products():
    rng = Random(1187)
    x = {(i, a, k): rng.randint(-30, 30) for i in range(3)
         for a in product((1, 2), repeat=2) for k in (1, 2)}
    y = {(i, k, j): rng.randint(-30, 30) for i in range(3)
         for k in (1, 2) for j in product(range(2), repeat=2)}
    f, target = tiny_products(x, y, 4)
    g, _ = tiny_products(x, y, 3)
    assert target == {k: -8 * f[k] + 19 * g[k] for k in target}
    assert target == {k: recover(f[k], g[k], 6, 3, 0) for k in target}
    print(f"Full small base reduction: {len(target)} outputs in three 4x2 by 2x4 products")


def poly_mul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def check_windows():
    rng = Random(139)
    count = 0
    for a, b, v in product(range(1, 6), repeat=3):
        s = a + b - 1
        c = s + v
        vec = lambda n: [rng.randrange(-10, 11) for _ in range(n)]
        u = vec(a)
        p = [vec(b) for _ in range(c + 1)]
        q = vec(a + v - 1) + [0] * b
        target = poly_mul(u, q)[a - 1:a - 1 + v]
        assert target == [sum(x * q[i + k] for i, x in enumerate(u[::-1])) for k in range(v)]
        for eps in (0, 1, -3, 7):
            w = []
            total = [0] * (s + c)
            for j in range(c):
                e = [l - r for l, r in zip(p[j] + [0], [0] + p[j + 1])]
                e[-1] += eps * q[j]
                w.append(poly_mul(u, e))
                for k, x in enumerate(w[-1]):
                    total[j + k] += x
            assert total[s:c] == [eps * x for x in target]
            w0 = total[:s]
            for j in range(c + 1):
                ref = poly_mul(u, p[j])
                assert all((z % eps if eps else z) == 0 for z in (x - y for x, y in zip(w0, ref)))
                if j < c:
                    w0 = [x - y for x, y in zip(w0[1:] + [0], w[j][1:])]
            count += 1
    print(f"Unequal-window tests: {count}")


def cycle(N, scores):
    lengths = [N, N, 2 * N]
    for i in (0, 1, 2, 2):
        c = sum(lengths) - 1
        z = [lengths[2], lengths[2], lengths[0] + lengths[1] - 1]
        old = scores[:]
        for t in range(3):
            if t == i:
                continue
            shared = 3 - i - t
            if shared == 2:
                assert z[t] == z[i]
                theta, gain = 1 / (c + 2), log(1 + 2 / c)
            else:
                assert (c + 1) * z[t] + z[i] == c * (z[t] + 1)
                theta, gain = z[i] / (c * (z[t] + 1)), 0
            scores[t] = (1 - theta) * old[t] + theta * old[i] + gain
        lengths[i] += 1
    return scores


def recover(two, three, a, b, modulus):
    """Recover x from 2**a x and 3**b x and count binary ring gates."""
    gates = 0

    def add(u, v):
        nonlocal gates
        gates += 1
        return (u + v) % modulus if modulus else u + v

    def negate(u):
        nonlocal gates
        gates += 1
        return (-u) % modulus if modulus else -u

    def recover_one(y, z, i):
        # y = 2**i x, z = 3x
        if i == 0:
            return y
        twice_x = recover_one(y, add(z, z), i - 1)
        return add(z, negate(twice_x))

    def recover_both(y, z, j):
        # y = 2**a x, z = 3**j x
        if j == 0:
            return z
        triple_x = recover_both(add(add(y, y), y), z, j - 1)
        return recover_one(y, triple_x, a)

    value = recover_both(two, three, b)
    assert gates == (2 + 3*a) * b
    return value


def check_descent():
    rng = Random(612)
    scalars = pairs = 0
    for modulus in (0, 1, 2, 3, 4, 6, 9, 12, 25):
        def reduce_base(x):
            return x % modulus if modulus else x

        for x in range(-12, 13):
            for q in (2, 3, 4, 8, 9, 16, 27):
                ring = PowerRoots(q, modulus)
                # Change the representative of x by an arbitrary cyclic
                # multiple of Phi_q, with independent coefficients modulo q/p.
                offsets = [rng.randint(-100, 100) for _ in range(ring.h)]
                v = [reduce_base(offsets[i % ring.h] + (x if i == 0 else 0))
                     for i in range(q)]
                assert ring.normalize(v[:]) == ring.base(x)
                assert reduce_base(v[0] - v[q-ring.h]) == reduce_base(x)
                scalars += 1
            for a, b in product(range(9), range(9)):
                two = reduce_base(2**a * x)
                three = reduce_base(3**b * x)
                assert recover(two, three, a, b, modulus) == reduce_base(x)
                pairs += 1
    print(f"Cyclic representatives checked: {scalars}")
    print(f"Scale recovery and gate counts checked: {pairs}")


def check_slope():
    v = [0.0] * 3
    for N in range(1, 10001):
        b = [0.5, 0.5, 0.0]
        a = cycle(N, b[:])
        assert max(abs(x - y - 1 / (4 * N)) for x, y in zip(a, b)) < 5 / (N * N)
        v = cycle(N, v)
    print(f"Score drift for 10000 cycles checked. Final discrepancy {v[2] - log(10001)/4:.6f}")


if __name__ == "__main__":
    check_interpolation()
    check_bezout()
    check_descent()
    check_tiny_products()
    check_windows()
    check_slope()
