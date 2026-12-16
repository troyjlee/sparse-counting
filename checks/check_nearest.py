"""Small checks for the fixed-length tape and batch decoder, independent of Lean."""

from collections import Counter
from itertools import product
from math import comb, prod


def check_seeds():
    # Include a deterministic source and mixed radices with singleton factors.
    sources = [(q,) for q in range(1, 258)]
    sources.extend(product(range(1, 7), repeat=3))
    for radices in sources:
        q = prod(radices)
        size = 1 << (q - 1).bit_length()
        counts = Counter()
        for seed in range(size):
            digits = []
            x = seed
            for m in reversed(radices):
                x, digit = divmod(x, m)
                digits.append(digit)
            assert x in (0, 1)
            counts[tuple(reversed(digits))] += 1
        assert len(counts) == q and max(counts.values()) <= 2
        assert sum(n == 2 for n in counts.values()) == size - q
    print(f"Fixed-length sources checked: {len(sources)}")


def alarm(v, masks):
    return any((v & mask).bit_count() % 2 for mask in masks)


def check_errors():
    for g in (1, 2):
        for v in range(1 << g):
            errors = sum(alarm(v, masks) != bool(v)
                         for masks in product(range(1 << g), repeat=6))
            assert errors * 64 == ((1 << g)**6 if v else 0)
    # Count ties against the correct answer. Use integer arithmetic throughout.
    for r in range(1, 65):
        wrong = sum(comb(r, i) * 15**(r - i) for i in range((r + 1)//2, r + 1))
        assert wrong * 2**r <= 16**r
    print("Six-mask tests and majority tails through 64 votes passed")


def check_witnesses():
    # Exhaust all databases of at most five two-bit strings. The first two
    # votes use the coordinate masks. Flip every answer of the third vote.
    total = 0
    for n in range(1, 6):
        for db in product(range(4), repeat=n):
            for g in range(1, n + 1):
                h = (n + g - 1) // g
                rows = [i if i < n else 0 for i in range(g*h)]
                groups = [rows[b*g:(b+1)*g] for b in range(h)]
                masks = [1 << j for j in range(g)] + [0] * (6 - g)
                for x in range(4):
                    distances = [(x ^ y).bit_count() for y in db]
                    if g == 1:
                        output = min(range(n), key=distances.__getitem__)
                    else:
                        hits = []
                        for t in range(3):
                            for b, group in enumerate(groups):
                                v = sum(1 << j for j, i in enumerate(group)
                                        if distances[i] <= t)
                                a = alarm(v, masks)
                                if sum((a, a, not a)) * 2 > 3:
                                    hits.append((t, b))
                        t, b = min(hits)
                        output = min(groups[b], key=distances.__getitem__)
                        assert distances[output] == t
                    assert 0 <= output < n and distances[output] == min(distances)
                    total += 1
    print(f"Exact witnesses checked: {total}")


if __name__ == "__main__":
    check_seeds()
    check_errors()
    check_witnesses()
