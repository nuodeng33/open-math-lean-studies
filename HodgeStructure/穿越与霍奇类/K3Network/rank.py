"""Two independent tangent tests over F_101 for an open family of septics."""
from itertools import combinations
from functools import lru_cache

p=101
def rank(rows):
    basis={}
    for r in rows:
        r=list(r)
        while True:
            j=next((j for j,x in enumerate(r) if x%p),None)
            if j is None:break
            if j not in basis:
                basis[j]=[x*pow(r[j],-1,p)%p for x in r]
                break
            r=[(x-r[j]*y)%p for x,y in zip(r,basis[j])]
    return len(basis)

def sample(n):
    c=n
    u=[]
    for i in range(98):
        c=(c*48271)%2147483647
        u.append(c%101)
    return [u[7*j:7*j+7] for j in range(14)]

def probe(A):
    N=7;domain=list(combinations(range(N),2))
    def pt(l,i,j):
        s,r,t=l
        return int((i,j)==(r,t))-int((i,j)==(t,r))
    basis=[(s,i,j) for s in (0,1) for i,j in domain]
    def linear(l,i,j):
        b=l[0]*7
        return sum(pt(l,i,k)*A[k+b][j] for k in range(7))
    sym=[[linear(l,i,j)+linear(l,j,i) for l in basis] for i in range(N) for j in range(i,N)]
    e=[[pt(l,0,j)*int(s==l[0]) for l in basis] for s in range(2) for j in range(1,N)]
    b=[[pt(l,j,1)*int(l[0]==0) for l in basis] for j in range(2,5)]
    return rank(sym), rank(sym+e),rank(sym+e+b)

def main():
    A=sample(1)
    print('B,C',A)
    val=probe(A)
    print('ranks',val)
    assert val==(28,39,42)
if __name__=='__main__':main()
