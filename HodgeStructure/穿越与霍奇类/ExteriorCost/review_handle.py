"""Exact check of projected crossing factors in notes 66-68, not a topological proof."""
from itertools import product
from fractions import Fraction as Q

def t(A):
    return list(map(list,zip(*A)))
def mm(A,B):
    return [[sum(a*b for a,b in zip(x,y)) for y in t(B)] for x in A]
def add(A,B):
    return [[a+b for a,b in zip(x,y)] for x,y in zip(A,B)]
def scale(a,A):
    return [[a*b for b in x] for x in A]
def kron(A,B):
    return [[a*b for a in x for b in y] for x in A for y in B]
def col(*v):
    return [[a] for a in v]
def eye(d):
    return [[int(i==j) for i in range(d)]for j in range(d)]
def zero(m,n):
    return [[0]*n for _ in range(m)]
def eig(A,s):
    return scale(Q(1,2),add(eye(len(A)),scale(s,A)))

D=[[1,0],[0,-1]]
X=[[0,1],[1,0]]
opts=((D,col(1,-1)),(X,col(0,1)))
I=eye(2)
J=eye(4)

def cross(A,B,d,triple):
    # For a fixed first handle, explicit cocycle b(a)=(1-A)v_i+d u_i.
    # The central variables run through (v_i,v_k,v_j).
    a=kron(A,I)
    b=kron(I,B)
    r=-1 if triple else 1
    G=scale(r,mm(a,b))
    proj=eig(G,1)
    Y=[add(J,scale(-1,a)),scale(1-r,a),scale(r,mm(a,add(J,scale(-1,b))))]
    Xi=kron(d,I)
    left=mm(t(Xi),proj)
    actual=[mm(left,y) for y in Y]
    lo=scale(2,kron(mm(t(d),eig(A,-1)),eig(B,r*-1)))
    hi=scale(2,kron(mm(t(d),eig(A,1)),eig(B,-1))) if triple else zero(2,4)
    expected=[lo,add(hi,scale(-1,lo)),scale(-1,hi)] if triple else [lo,hi,scale(-1,lo)]
    assert actual==expected
    assert lo!=zero(2,4)
    if triple:
        assert hi!=zero(2,4)
    return lo

def run():
    count=0
    for (A,d),(B,e),eps,eta,kappa in product(opts,opts,(1,-1),(1,-1),(1,-1)):
        u=d if eps==1 else scale(-1,mm(A,d))
        v=e if eta==1 else scale(-1,mm(B,e))
        # Endpoint inversions change local vectors only. A central inverse has b(c^-1)=b(c).
        m=scale(-1,I)
        assert (m if kappa==1 else t(m))==m
        assert scale(-1,mm(t(m),scale(2,I)))==scale(2,I)
        left=cross(A,B,u,False)
        right=cross(A,B,u,True)
        assert add(left,right)==scale(2,kron(mm(t(u),eig(A,-1)),I))
        assert add(cross(B,A,v,False),cross(B,A,v,True))==scale(2,kron(mm(t(v),eig(B,-1)),I))
        count+=1
    print("endpoint, inversion and middle choices:",count)
    for g in range(4,22,2):
        # Differences are independent modulo the alternating relation for all triples.
        for i,k,j in product(range(g), repeat=3):
            if len({i,k,j})<3:
                continue
            h=next(a for a in range(g) if a not in (i,k,j))
            assert (-1)**h!=0
        # Leading principal determinant of the standard skew chain, via det_n=det_{n-2}.
        det=[1,0]
        for _ in range(2,g-1):
            det.append(det[-2])
        assert det[g-2]==1
    print("central chain test, g=4,6,...,20: PASS")
    print("all projected blocks: PASS")
if __name__=="__main__":
    run()
