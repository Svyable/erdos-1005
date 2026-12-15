from fractions import Fraction
from math import gcd, isqrt

def check(ok,msg):
    if not ok:raise AssertionError(msg)

def atom_pairs(n):
    G=sorted({Fraction(a,b) for b in range(1,n+1) for a in range(b+1)})
    m=len(G)
    for i in range(len(G)-1,-1,-1):
        x=G[i]
        j=next((j for j in range(i+1,m) if x.numerator<G[j].numerator and G[j].denominator<x.denominator),m)
        if j<m:
            yield x,G[j]
            m=j

def prime(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))

def pp(t):
    for p in range(2,t+1):
        if prime(p):
            v=p
            while v<t:v*=p
            if v==t:return p
    return None

def run():
    atoms=rect=axis=powers=primecaps=0
    ppbase={t:pp(t) for t in range(1,201)}
    for n in list(range(4,81))+[100,150,191,200]:
        for x,y in atom_pairs(n):
            a,b=x.numerator,x.denominator
            c,d=y.numerator,y.denominator
            atoms+=1
            for e in range(a,c+1):
                for f in range(d,b+1):
                    if gcd(e,f)==1:
                        check(e in (a,c) and f in (b,d),(n,x,y,e,f))
                    rect+=1
            for f in range(d+1,b):
                check(gcd(a,f)>1 and gcd(c,f)>1,('den gap',n,x,y,f))
                axis+=1
                p=ppbase[f]
                if p is not None:
                    check(a%p==0 and c%p==0,('den pp',n,x,y,f))
                    powers+=1
                if c==a+1:check(p is None,('consecutive',n,x,y,f))
            for e in range(a+1,c):
                check(gcd(e,b)>1 and gcd(e,d)>1,('num gap',n,x,y,e))
                axis+=1
                p=ppbase[e]
                if p is not None:
                    check(b%p==0 and d%p==0,('num pp',n,x,y,e))
                    powers+=1
            if prime(a) or prime(c):
                check(b-d<=2,('prime cap',n,x,y))
                primecaps+=1
    # Boundary of the universal gap-two claim: actual atom with gap 3.
    x,y=Fraction(14,191),Fraction(15,188)
    check((x,y) in set(atom_pairs(200)),('gap 3 actual atom',x,y))
    check(x.denominator-y.denominator==3 and not prime(x.numerator) and not prime(y.numerator),'gap boundary')
    check([ppbase[f] for f in (189,190)]==[None,None],'prime power absence')
    # Removing atomicity invalidates rectangle exclusion; a genuine
    # bad pair at order 8 contains primitive noncorner (2,7).
    x,y=Fraction(1,8),Fraction(3,5)
    check(x<y and x.numerator<y.numerator and y.denominator<x.denominator,'bad pair')
    z=Fraction(2,7)
    check(x<z<y and gcd(2,7)==1,'noncorner primitive')
    print(f'PASS {atoms} atomic intervals, {rect} lattice points, {axis} gap positions, {powers} prime-power positions, {primecaps} prime-numerator caps; n=200 gap-three and non-atomic falsifiers')
if __name__=='__main__':run()
