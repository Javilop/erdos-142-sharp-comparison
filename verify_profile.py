"""Exact independent checks for The sharp doubling constant for interval comparisons.

Standard library only. The optional finite audit does not use a linear solver.
The paper proves the unbounded statements and the rounding argument.
"""
from functools import lru_cache
from fractions import Fraction as Q
from bisect import bisect_right
from itertools import combinations

LEFT = [(0, 0), (1, 4), (3, 10), (27, 68), (36, 80), (39, 86), (40, 89),
        (41, 93), (42, 96), (45, 102), (54, 114), (72, 126), (78, 132), (80, 135)]
POINTS = LEFT + [(162 - x, 274 - y) for x, y in reversed(LEFT)] + [(324, 320)]
K = [x for x, _ in POINTS]
U = [0, 1, 2, 2, 3, 4, 4, 4, 4, 5, 5, 6, 6, 7, 8, 8, 8, 8, 8]


def check(ok, *witness):
    if not ok:
        raise ValueError(witness)


@lru_cache(maxsize=50000)
def H(t):
    t = Q(t)
    check(t >= 0, "domain", t)
    n, r = divmod(t, 324)
    i = bisect_right(K, r) - 1
    x, y = POINTS[i]
    X, Y = POINTS[i + 1]
    return 160*n + (y + (r - x)*Q(Y-y, X-x))/2


def geometry():
    check(K == sorted(set(K)) and K[0] == 0 and K[-1] == 324, "order")
    check(H(0) == 0 and H(162) == 137 and H(324) == 160, "ratio")
    for x, X in zip(K, K[1:]):
        slope = (H(X)-H(x))/(X-x)
        check(Q(23, 162) <= slope <= 2 and (648*slope).denominator == 1, "slope", x)
    for x in K + [2]:
        check(40*x <= 81*H(x) and H(x) <= 2*x, "global bounds", x)
        check(x > 162 or 3*H(x) >= 2*x, "lower", x)
        check(x < 2 or 4*H(x) <= 7*x, "upper", x)
    check(H(1) == 2, "initial segment")
    print("PASS knots, slopes, linear bounds, H(162) = 137, H(324) = 160")


def plane():
    # Representatives for x,y in a full period. For separation with x
    # already past a period, the spare 160 covers H(x mod 324) by monotonicity.
    # Otherwise y <= x is inside a single square. In either domain the defect
    # is affine except at x or y in K, or at m*x+y in K+324*Z.
    for m in [1, 2]:
        points = {(Q(x), Q(y)) for x in K for y in K}
        for j in range(m + 1):
            for k in K:
                t = 324*j+k
                for a in K:
                    points.add((Q(a), Q(t-m*a)))
                    points.add((Q(t-a, m), Q(a)))
                if m == 2:
                    points.add((Q(t, 3), Q(t, 3)))
        count = 0
        for x, y in sorted(points):
            if not (0 <= x <= 324 and 0 <= y <= 324) or (m == 2 and y > x):
                continue
            delta = H(m*x+y)-H(x)-H(y)
            check(delta <= 0 if m == 1 else delta >= 0, "face", m, x, y, delta)
            count += 1
        check(count == (2057 if m == 1 else 1698), "vertex count", m, count)
        print("PASS", count, "vertices for", "subadditivity" if m == 1 else "separation")


def small_bounds():
    # Traverse each free subset once. Appending t can create only a progression
    # that ends at t. Record the maxima for all initial intervals in one walk.
    best = [0] * 19
    fives = set()

    def extend(n, mask, size):
        best[n] = max(best[n], size)
        if n == 9 and size == 5:
            fives.add("".join(str(i) for i in range(9) if (mask >> i) & 1))
        if n == 18:
            return
        extend(n+1, mask, size)
        if all(not ((mask >> (n-d)) & (mask >> (n-2*d)) & 1)
               for d in range(1, n//2 + 1)):
            extend(n+1, mask | (1 << n), size+1)

    extend(0, 0, 0)
    check(best == U, "table", best)
    check(fives == {"01378", "02378", "01568", "01578"}, "five-sets", fives)
    for word, want in zip(["01378", "02378", "01568", "01578"],
                          [{10, 12, 17}, {10, 15, 17}, {13, 14, 17}, {12, 17}]):
        banned = {2*y-x for x, y in combinations(map(int, word), 2)}
        check(set(range(9, 18))-banned == want, "tail", word)
    print("PASS maxima through 18, four five-sets and all four second-half tests")


def products():
    for a in range(1, 36):
        j, s = divmod(a, 18)
        q, b = 2*a-1, 8*j+U[s]
        if a >= 19:
            check(15*b <= 4*q, "middle range", a)
        # A shift by 324 adds 160*(q-b) to the defect. On the first period
        # its knots all belong to K or (K + 324*Z)/q. Test the latter set
        # and K explicitly, independently of the shorter paper argument.
        vertices = {Q(v) for v in K}
        vertices.update(Q(324*i + v, q) for i in range(q) for v in K)
        for t in vertices:
            check(H(q*t) >= b*H(t), "Stanley", a, t)
        if a >= 2:
            check(200*(q-b) > b*q, "rounding margin", a)
    for s in range(18):
        check(81*(16+U[s]) <= 20*(71+2*s), "tail", s)
    check(20*36-81*8 == 72, "tail induction")
    print("PASS lifts for 1 to 35, all 18 tail residues and the induction increment")


def main():
    geometry()
    plane()
    small_bounds()
    products()


if __name__ == "__main__":
    main()
