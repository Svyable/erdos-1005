"""Independent exact Farey check; finite evidence, no infinite proof.

The fast scan uses Farey's recurrence and a monotone shrinking search window.
A small independent gcd-grid oracle checks the recurrence and minimum.
All guards survive python -O.
"""
from fractions import Fraction
from math import gcd
import sys

def require(condition, detail):
    if not condition:
        raise RuntimeError(detail)

def farey(n):
    require(n >= 1, ("positive order required", n))
    a, b, c, d = 0, 1, 1, n
    yield a, b
    while True:
        yield c, d
        if c == d == 1:
            return
        k = (n + b) // d
        a, b, c, d = c, d, k*c-a, k*d-b

def expected(n):
    exceptions = (7,9,11,15,19,23,25,27,31,35,39,49,51,63,91)
    correction = 2 if n in (15,27) else int(n in exceptions)
    return n//4 + {0:1, 3:4}.get(n%4, 2) - correction

def exact(n):
    fs = list(farey(n))
    best, witness = len(fs), None
    for i, (a,b) in enumerate(fs):
        # Any omitted j has j-i-1 >= the best value already witnessed.
        for j in range(i+1, min(len(fs), i+best+1)):
            c, d = fs[j]
            if (a-c)*(b-d) < 0:
                best, witness = j-i-1, (a,b,c,d)
                break
    return (best, witness) if witness is not None else None

def grid_oracle(n):
    fs = sorted({Fraction(a,b) for b in range(1,n+1)
                 for a in range(b+1) if gcd(a,b) == 1})
    counts = [j-i-1 for i,x in enumerate(fs)
              for j,y in enumerate(fs) if i < j
              and (x.numerator-y.numerator)*(x.denominator-y.denominator)<0]
    return fs, min(counts) if counts else None

def controls():
    for n in range(1,21):
        fs, v = grid_oracle(n)
        require(fs == [Fraction(a,b) for a,b in farey(n)],
                ("enumeration mismatch", n))
        got = exact(n)
        require((None if got is None else got[0]) == v,
                ("minimum mismatch", n, got, v))
    for n in (1,2,3):
        require(exact(n) is None, ("unexpected below-domain witness", n))
    require(exact(4)[0] == 2, "first defined order")
    require(exact(7)[0] != 7//4+4, "exception deletion must be falsified")
    require(exact(4)[0]+2 != expected(4), "inclusive-boundary mutation must fail")
    print("Controls: independent gcd grid 1..20; n<4 boundary; exception and interval mutations PASS")

def main(end):
    require(end >= 4, ("invalid upper endpoint", end))
    controls()
    for n in range(4,end+1):
        got = exact(n)
        require(got is not None, ("missing bad pair",n))
        value, (a,b,c,d) = got
        require(value == expected(n), (n,value,expected(n),(a,b,c,d)))
        x, y = Fraction(a,b), Fraction(c,d)
        require(x < y and (a-c)*(b-d)<0, ("invalid witness", n))
        require(max(b,d) <= n and gcd(a,b) == gcd(c,d) == 1,
                ("non-Farey witness", n))
    print(f"Exact independent checks: 4 <= n <= {end}; PASS")

if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv)>1 else 120)
