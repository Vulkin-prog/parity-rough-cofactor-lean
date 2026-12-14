#!/usr/bin/env python3
"""Exact finite checks of some new lemmas. Uses the Python standard library."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod, gcd, lcm, isqrt
from random import Random
import json


def primes(y):
    return tuple(p for p in range(2, y+1)
                 if all(p % d for d in range(2, isqrt(p)+1)))


def parts(n, P):
    t = n
    for p in P:
        while t % p == 0:
            t //= p
    return n//t, t


def sites(n):
    return n+1, 3*n+1, 3*n+2


def readings():
    total = wide = proper = joint = 0
    for X, y in product([13, 28, 96, 509, 4000, 9097, 20_000], [3, 5, 7, 11, 17, 23]):
        P = primes(y)
        labels = {n: tuple(parts(m, P)[0] for m in sites(n)) for n in range(X+1, 2*X+1)}
        freq = Counter(labels.values())
        total += len(labels)
        E = {n: d for n, d in labels.items() if
             lcm(*d) >= X and all(a*b < X for a, b in combinations(d, 2))}
        for n, d in labels.items():
            if lcm(*d) >= X:
                assert freq[d] == 1
                wide += 1
            if n in E:
                assert all(r < m for r, m in zip(d, sites(n)))
        proper += len(E)
        def pair_counts(D):
            return [Counter((d[i], d[j]) for d in D.values()) for i, j in combinations(range(3), 2)]
        cells = pair_counts(E)
        def counts(d, cs):
            return [c[a, b] for c, (a, b) in zip(cs, combinations(d, 2))]
        joint += sum(min(counts(d, cells)) >= 2 for d in E.values())
        if (X, y) == (4000, 11):
            d = labels[4034]
            assert d == (15, 49, 8) and lcm(*d) == 5880
            assert counts(d, pair_counts(labels)) == [2, 5, 3]
    return dict(rows=total, period_at_least_X=wide, all_products_below_X_and_period=proper,
                all_three_pairs_repeated_within_that_set=joint)


def pack():
    tested = triples = crossing = 0
    rng = Random(8425)
    for X in [12, 29, 111, 333, 815]:
        for y in [2, 3, 7, 11, 19, 101]:
            P = primes(y)
            for spec in [None, (1, 0, 1, 1), (1, -5, 3, 4), (5, 3, 2, -2)]:
                if spec is None:
                    k, e, r, A, B = 9, 1, 9*X*X, 7, 16
                    def row(n):
                        return n*prod(sites(n)), 9*n*(n+1)+1
                else:
                    a, b, c, d = spec
                    k, e, r, A, B = 4*a*c, (a*d-b*c)**2, a*c*X, 5, 25
                    def row(n):
                        return (a*n+b)*(c*n+d), 2*a*c*n+a*d+b*c
                for rule in range(3):
                    hist = defaultdict(list)
                    for n in range(X+1, 2*X+1):
                        v, u = row(n)
                        assert k*v+e == u*u and r <= u <= A*r
                        s, t = parts(v, P)
                        if rule == 1:
                            s, t = v, 1
                        elif rule == 2:
                            t = gcd(v, rng.randint(1, 55))
                            s = v//t
                        hist[t].append((s, u))
                    seen = set()
                    for cells in hist.values():
                        for s, x in cells:
                            for t, w in cells:
                                if x == w:
                                    continue
                                assert t <= B*s and s != t
                                code = (s, t, e*(x if t < s else w)//r)
                                assert code[2] <= e*A and code not in seen
                                seen.add(code)
                                crossing += s <= X < t
                    triples += len(seen)
                    tested += 1
    return dict(experiments=tested, ordered_collisions=triples, first_only_below_cap_X=crossing)


def hyperbolas():
    # All reduced targets for this fixed, intentionally sparse family.
    rng = Random(24578849)
    tests = 0
    for q in range(1, 100):
        U, V = rng.randint(1, 100), rng.randint(1, 150)
        A = [i for i in range(U) if rng.randrange(3)]
        B = [i for i in range(V) if rng.randrange(4)]
        hits = Counter(a*b % q for a, b in product(A, B))
        u, v = [Counter(x % q for x in F) for F in (A, B)]
        phi = sum(gcd(d, q) == 1 for d in range(q))
        for c in range(q):
            if gcd(c, q) > 1:
                continue
            curve = [(d, c*pow(d, -1, q) % q) for d in range(q) if gcd(d, q) == 1]
            assert len(curve) == phi and len({r for _, r in curve}) == phi
            assert sum(u[d]*v[r] for d, r in curve) == hits[c]
            err = abs(hits[c]*q**2 - len(A)*len(B)*phi)
            assert err <= sum(abs(q*u[d]-len(A))*abs(q*v[r]-len(B)) +
                              abs(q*u[d]-len(A))*len(B)+abs(q*v[r]-len(B))*len(A)
                              for d, r in curve)
            tests += 1
    return dict(targets=tests)


def margins():
    tests = 0
    for L in [14+Q(1, 10000), 15, 33, 75, 120, 121, 1000]:
        for s in [Q(1, 1000), Q(1, 3), Q(99, 100), Q(99999, 100000)]:
            k = s*(L-14)/6
            t = (L-14-6*k)/100
            b, w = k+2+5*t, t/4
            P = 2*b-2*t
            R = (L-P)/2
            assert 1 < P-w and P+w < 2*(b-w)
            assert 1+2*(b+w) < R-2*w
            for i, j, h, g in product([-1, 1], repeat=4):
                a = L-P+2*i*w
                d = b+j*w
                e = b+h*w
                f1, f2 = (2+t, 0) if g < 0 else (0, 2+t)
                assert a+d+e > L
                assert all(x+y <= L-k-t for x, y in combinations([a, d+f1, e+f2], 2))
                tests += 1
    return dict(endpoints=tests, at_L_120=str(Q(120-14, 6)), source_bound=str(Q(59, 5)))


if __name__ == "__main__":
    print(json.dumps({f.__name__: f() for f in [readings, pack, hyperbolas, margins]},
                     sort_keys=True, indent=2))
