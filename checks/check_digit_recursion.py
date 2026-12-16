"""Check the drift and quantile estimates for the interval recursion."""
from collections import Counter
from fractions import Fraction
from math import e, log, pi, sqrt

counts = Counter()


def check_drift(p):
    powers = [p**j for j in range(5)]
    C = Fraction(p, 6)
    T = sum(Fraction(1, pj) for pj in powers)
    S = sum(Fraction(j, pj) for j, pj in enumerate(powers))
    drift = log(e * C * S * log(p))
    bound = {3: 1.06, 5: 1.12, 7: 1.19}.get(p, 1.0)
    assert drift > log(bound)
    counts["prime constants"] += 1

    # Set w/D equal to a large power of p. Use K a perfect square
    # and vary its square root to approach both extremal grid phases.
    ratio = p**14
    for i in range(401):
        target = (1 + Fraction((p-1)*i, 401))/T
        root = -(-(ratio * target / C) // 1)
        x = C * root / ratio
        assert Fraction(1, 1)/T <= x < p/T
        orders = [pj * ((C*root)//pj) for pj in powers]
        orders[0] = ratio - sum(q//pj for q, pj in zip(orders[1:], powers[1:]))
        assert all(0 <= q <= Fraction(167, 1000)*p*root for q in orders)
        assert all(q % pj == 0 for q, pj in zip(orders, powers))
        probs = [Fraction(q, ratio*pj) for q, pj in zip(orders, powers)]
        assert sum(probs) == 1
        assert 0 <= C*root+4-orders[0]
        expected = sum(a * log(Fraction(ratio*pj, root)) for a, pj in zip(probs, powers))
        continuous = log(C/x) + x * S * log(p)
        assert 0 <= continuous - drift + 1e-13
        assert continuous - 10*log(p)/ratio - 1e-12 <= expected <= continuous + 1e-12
        assert expected > 0.06
        counts["budget allocations"] += 1
        counts["integer exponents"] += len(orders)


def check_quantiles():
    # The first inequality allows total variation 1e-6 and error 2^-20.
    assert sqrt(Fraction(2, 27)) - 1e-3 - 2**-10 > .270
    assert .167/(.270*sqrt(2*pi)) < .25
    counts["normal estimates"] += 2


if __name__ == "__main__":
    check_quantiles()
    for prime in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        check_drift(prime)
    for key in sorted(counts):
        print(f"{key}: {counts[key]}")
