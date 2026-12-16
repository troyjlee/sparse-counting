"""Cross-check the expansion scan against Boolean inversion, including every prefix."""
from collections import Counter
from itertools import product

from check_sparse_count import tree


def insert(poly, mask, value, p):
    value = (poly.get(mask, 0) + value) % p
    if value:
        poly[mask] = value
    else:
        poly.pop(mask, None)


def merge(left, right, transform, p):
    q = len(left)
    result = [{} for _ in range(q)]
    for i, row in enumerate(left):
        for j, col in enumerate(right):
            dest = result[(i + transform(j)) % q]
            for a, c in row.items():
                for b, d in col.items():
                    insert(dest, a | b, c * d, p)
    return result


def invert(values, residue, q, p):
    """Exact coefficient vector computed independently from the truth table."""
    a = [int(x % q == residue) for x in values]
    bit = 1
    while bit < len(a):
        for mask in range(len(a)):
            if mask & bit:
                a[mask] = (a[mask] - a[mask ^ bit]) % p
        bit *= 2
    return {mask: c for mask, c in enumerate(a) if c}


def scan(children, transform, p, q, counts):
    """The second component is the integer oracle, independent of modular reduction."""
    result = [{0: 1}] + [{} for _ in range(q - 1)]
    sums = [0] * len(children[0][1])
    for cells, values in children:
        result = merge(result, cells, transform, p)
        sums = [a + transform(b) for a, b in zip(sums, values)]
        for r, poly in enumerate(result):
            assert poly == invert(sums, r, q, p)
            assert all(mask.bit_count() <= q - 1 for mask in poly)
            counts["collected prefix indicators"] += 1
    return result, sums


def compile_slots(wires, n, p, q, counts):
    if len(wires) <= 2:
        inputs = []
        for i in wires:
            cells = [{0: 1}] + [{} for _ in range(q - 1)]
            if i is not None:
                insert(cells[0], 1 << i, -1, p)
                insert(cells[1 % q], 1 << i, 1, p)
            values = [0 if i is None else (z >> i) & 1 for z in range(1 << n)]
            inputs.append((cells, values))
        return [scan(inputs, lambda x: x, p, q, counts)]
    b = 1 << (len(wires).bit_length() // 2)
    rows = [compile_slots(wires[i:i+b], n, p, q, counts)
            for i in range(0, len(wires), b)]
    # At every split tested here the promotion factor is p.
    return [scan(column, transform, p, q, counts)
            for column in zip(*rows)
            for transform in (lambda x: x - x % p, lambda x: p * (x % p))]


def check():
    counts = Counter()
    for p in (2, 3, 5):
        for wires in (tuple(range(8)), (3, 1, None, 3, 2, 0, 2, None)):
            n = 1 + max(i for i in wires if i is not None)
            oracle = [tree([0 if i is None else (z >> i) & 1 for i in wires], p)[0]
                      for z in range(1 << n)]
            for q in (1, p, p*p):
                slots = compile_slots(wires, n, p, q, counts)
                assert list(zip(*(values for _, values in slots))) == oracle
                counts["slot vectors"] += 1 << n

    # One uniform list serves all proposed sample counts, including the endpoints.
    for m in (1, 2, 3, 4):
        for h in range(m + 1):
            words = Counter(tuple(int(i < h) for i in indices)
                            for indices in product(range(m), repeat=5))
            for word in product(range(2), repeat=5):
                ones = sum(word)
                assert words[word] == h**ones * (m-h)**(5-ones)
                counts["synthetic probabilities"] += 1

    for name, total in sorted(counts.items()):
        print(f"{name}: {total}")


if __name__ == "__main__":
    check()
