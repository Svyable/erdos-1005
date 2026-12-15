#!/usr/bin/env python3
"""Independent exact Farey enumeration for the all-residue upper witness."""
from fractions import Fraction
from math import gcd

def require(condition, message):
    if not condition:
        raise SystemExit(message)

def farey(n):
    return sorted({
        Fraction(a, b)
        for b in range(1, n + 1)
        for a in range(b + 1)
        if gcd(a, b) == 1
    })

def between(n, x, y):
    return [q for q in farey(n) if x < q < y]

checks = 0
for m in range(1, 31):
    x = Fraction(2*m, 4*m+1)
    y = Fraction(2*m+1, 4*m)
    require(x.numerator < y.numerator and x.denominator > y.denominator,
            "reduced endpoint ordering failed")
    for r in (1, 2):
        n = 4*m+r
        inside = between(n, x, y)
        require(len(inside) == m+2, f"nonthree count failed at {n}")
        require(x not in inside and y not in inside, f"strict endpoints failed at {n}")
        checks += 1
    if m >= 2:
        n = 4*m+3
        inside = between(n, x, y)
        require(len(inside) == m+4, f"three count failed at {n}")
        require(len(inside) > m+2, f"cutoff mutation escaped at {n}")
        checks += 1

old = between(7, Fraction(2, 5), Fraction(3, 4))
require(len(old) == 6 and Fraction(5, 7) in old, "order-seven falsifier lost")
repair = between(7, Fraction(1, 6), Fraction(2, 5))
require(repair == [Fraction(1, 5), Fraction(1, 4), Fraction(2, 7), Fraction(1, 3)],
        "separate order-seven witness failed")
require(len(between(10, Fraction(4, 9), Fraction(5, 8))) == 4,
        "positive cutoff control failed")
require(len(between(11, Fraction(4, 9), Fraction(5, 8))) == 6,
        "perturbed cutoff control failed")
print(f"FAREY_WITNESS_REPLAY=PASS: {checks} residue counts; strict endpoints; "
      "order-seven falsifier and repair; cutoff perturbation pair")
print("Scope: finite independent replay only, no uniform lower bound certified.")
