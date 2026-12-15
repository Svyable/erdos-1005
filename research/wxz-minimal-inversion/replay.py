from fractions import Fraction
from itertools import combinations
def check(ok,msg):
    if not ok:raise AssertionError(msg)
def bad(x,y):return x<y and x.numerator<y.numerator and x.denominator>y.denominator
def comparable(x,y):return (x.numerator<=y.numerator and x.denominator<=y.denominator) or (y.numerator<=x.numerator and y.denominator<=x.denominator)
def corner(x,y,z):return (z.numerator<=x.numerator and z.denominator<=y.denominator) or (z.numerator>=y.numerator and z.denominator>=x.denominator)
pairs=atoms=0
first=None
for n in range(4,31):
    G=sorted({Fraction(a,b) for b in range(1,n+1) for a in range(b+1)})
    N=len(G)
    rows=[[j for j in range(i+1,N) if bad(G[i],G[j])] for i in range(N)]
    firstbad=[min(js,default=N) for js in rows]
    best=min(j-i-1 for i,js in enumerate(rows) for j in js)
    atom_min=N
    for i,js in enumerate(rows):
        for j in js:
            pairs+=1
            atomic=firstbad[i]==j and all(firstbad[u]>j for u in range(i+1,j))
            interior=G[i+1:j]
            corners=all(corner(G[i],G[j],z) for z in interior)
            chain=all(comparable(u,v) for u,v in combinations(interior,2)) if corners else False
            check(atomic==(corners and chain),(n,G[i],G[j]))
            if atomic:
                atoms+=1
                atom_min=min(atom_min,j-i-1)
            if j-i-1==best:check(atomic,'global minimum not atomic')
            if corners and not chain and first is None:first=(n,str(G[i]),str(G[j]))
    check(best==atom_min,n)
print(f'PASS {pairs} bad pairs; {atoms} atomic pairs; first corner-only counterexample in scan: {first}')
