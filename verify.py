"""Exact finite checks using only the standard library."""
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from collections import Counter

if not __debug__:
    raise RuntimeError("Checks require assertions")

counts = Counter()
zero = F(0)


def direct(v, c):
    n, V = len(v), sum(v)
    build = V >= n * c
    taxes = []
    for i, x in enumerate(v):
        other = sum(v[:i] + v[i+1:])
        refund = (n-1)*c
        tax = max(other, refund) - (other if build else refund)
        assert tax >= 0 and (x if build else c) >= tax
        taxes.append(tax)
    return sum(taxes)


def bounds(n, d, c):
    r = (n-1)*abs(1-c)
    values = [k*max(zero, (n-k)*d/n-r) for k in range(1, n)]
    return max(values), values.index(max(values))+1


def joint(n, p, b, c):
    # Form the endpoint profile directly by pouring mass into low coordinates.
    room, mass = p+b, n*b
    z = [-b]*n
    for i in range(n):
        step = min(mass, room)
        z[i] += step
        mass -= step
    assert mass == 0 and max(z) == p and min(z) == -b
    r = (n-1)*abs(1-c)
    if n == 2:
        expected = max(zero, p-r)
    else:
        k = min(n-2, n*b//room) if room else 1
        t = (n-k-1)*b-k*p
        assert k >= 1 and -b <= t <= p
        expected = k*max(zero, p-r)+max(zero, t-r)
    assert direct([1+x if c <= 1 else 1-x for x in z], c) == expected
    counts["joint constructions"] += 1
    return expected


def service(v):
    n, q = len(v), max(v)
    assert sum(v) == n and min(v) >= 0 and q < n
    # Concentrate funding on one highest type. Check direct utility deviations.
    for i, x in enumerate(v):
        gift = q*q if i == v.index(q) else zero
        for y in (zero, x, q/2, q, (q+n)/2, F(n)):
            new = y*y-(q*q-gift)
            if new >= 0:
                assert 2*x*y-new <= 2*x*q-gift
                counts["feasible service deviations"] += 1
            assert sum(2*t*y for t in v)-y*y <= n*n
    return q


def check(v):
    n, d = len(v), max(v)-min(v)
    q = service(v)
    floor = 1+d/n
    assert 1-q/n <= 1-floor/n and 1-q*q/(n*n) <= 1-floor*floor/(n*n)
    counts["normalized profiles"] += 1
    for offset in [-1, F(-1, 2), F(-1, 8), 0, F(1, 8), F(1, 2), 1]:
        c = 1+F(offset, n-1)
        burn = direct(v, c)
        bound, _ = bounds(n, d, c)
        sign = 1 if c <= 1 else -1
        z = [sign*(x-1) for x in v]
        hurdle = (n-1)*abs(1-c)
        assert burn == sum(max(0, x-hurdle) for x in z)
        assert burn <= joint(n, max(z), -min(z), c) <= bound
        assert burn / (n*max(F(1), c)) <= d/4
        counts["binary project cases"] += 1


def families():
    for n in range(2, 17):
        for d in [zero, F(1, 5), F(2, 3), F(1)]:
            q = 1+d/n
            v = [q-d]+[q]*(n-1)
            assert service(v) == q and max(v)-min(v) == d
            counts["service extremizers"] += 1
            for offset in range(-4, 5):
                c = 1+F(offset, 4*(n-1))
                bound, winner = bounds(n, d, c)
                if offset == 0:
                    assert bound == d*(n*n//4)/n
                for k in range(1, n):
                    hi = (n-k)*d/n
                    z = [hi]*k+[hi-d]*(n-k)
                    w = [1+x if c <= 1 else 1-x for x in z]
                    assert min(w) >= 0 and sum(w) == n and max(w)-min(w) == d
                    paid = direct(w, c)
                    assert paid == k*max(0, hi-(n-1)*abs(1-c))
                    if k == winner:
                        assert paid == bound
                        counts["burn extremizers"] += 1
                    counts["two-level profiles"] += 1


def bbv(w, a, base):
    # Enumerate active sets, solving their linear market-clearing equations.
    answers = []
    for mask in product((0, 1), repeat=len(w)):
        Q = (base+sum(x*m for x, m in zip(w, mask)))/(1+sum(y*m for y, m in zip(a, mask)))
        g = [max(zero, x-y*Q) for x, y in zip(w, a)]
        if all((t > 0) == m for t, m in zip(g, mask)):
            assert base+sum(g) == Q
            answers.append((Q, g))
    assert len(answers) == 1
    return answers[0]


def foundations():
    for x, c, R, S, report in product(map(F, range(5)), repeat=5):
        def utility(bid):
            return (x+R if bid+R >= c+S else c+S)-max(R, S)
        assert utility(x) >= max(zero, utility(report))
        counts["DSIC comparisons"] += 1
    for w in product(map(F, range(4)), repeat=3):
        for a in product([F(1, 2), F(1), F(2)], repeat=3):
            base = zero
            Q, g = bbv(w, a, base)
            counts["BBV economies"] += 1
            taxes = [[x/2 for x in g], g]
            active = [i for i, x in enumerate(g) if x]
            if len(active) > 1:
                i, j = active[:2]
                t = [zero]*3
                t[i], t[j] = g[i], -g[i]
                taxes.append(t)
            for t in taxes:
                w2 = [x-y for x, y in zip(w, t)]
                Q2, g2 = bbv(w2, a, base+sum(t))
                assert Q2 == Q and all(x-y == z for x, y, z in zip(g, t, g2))
                counts["tax and transfer checks"] += 1


def main():
    foundations()
    for n in range(2, 8):
        for raw in combinations_with_replacement(range(7), n):
            if raw[0] == 0:
                check([1+F(n*x-sum(raw), 6*n) for x in raw])
    families()
    for key in sorted(counts):
        print(f"{key}: {counts[key]}")
    print("PASS (exact integer and rational arithmetic)")


if __name__ == "__main__":
    main()
