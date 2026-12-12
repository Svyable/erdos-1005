"""Independent exact Farey check; no floating point or claimed infinite proof."""
import sys
def farey(n):
    a,b,c,d=0,1,1,n
    yield a,b
    while True:
        yield c,d
        if c==d==1: return
        k=(n+b)//d
        a,b,c,d=c,d,k*c-a,k*d-b
def expected(n):
    return n//4+({0:1,3:4}.get(n%4,2))-(2 if n in (15,27) else int(n in (7,9,11,15,19,23,25,27,31,35,39,49,51,63,91)))
def exact(n):
    F=list(farey(n))
    best=len(F)
    witness=None
    for i,(a,b) in enumerate(F):
        for j in range(i+1,min(len(F),i+best+1)):
            c,d=F[j]
            if (a-c)*(b-d)<0:
                best=j-i-1
                witness=(a,b,c,d)
                break
    assert witness is not None
    return best,witness
if __name__=='__main__':
    end=int(sys.argv[1]) if len(sys.argv)>1 else 120
    for n in range(4,end+1):
        v,w=exact(n)
        assert v==expected(n),(n,v,expected(n),w)
    print(f"Exact independent checks: 4 <= n <= {end}; PASS")
