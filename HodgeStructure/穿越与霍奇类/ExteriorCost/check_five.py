"""Rational and integral checks on the local ordinary quintuple Milnor lattice."""
from fractions import Fraction as F
from itertools import combinations

def echelon(A):
    B=[list(map(F,row)) for row in A]
    piv=[]
    det=F(1)
    for j in range(len(A[0])):
        i=len(piv)
        k=next((k for k in range(i,len(A)) if B[k][j]),None)
        if k is None:
            continue
        if i!=k:
            B[i],B[k]=B[k],B[i]
            det*=-1
        v=B[i][j]
        det*=v
        B[i]=[x/v for x in B[i]]
        for k in range(len(A)):
            if k!=i:
                B[k]=[x-y*B[k][j] for x,y in zip(B[k],B[i])]
        piv.append(j)
    return piv,B,(det if len(piv)==len(A) else 0)

def row(i):
    return [int(i==j) for j in range(16)]
def phi(i,j):
    return int(i==j)-int(i+1==j)
def seif(i,j):
    return phi(i//4,j//4)*phi(i%4,j%4)

G=[[-seif(i,j)-seif(j,i) for j in range(16)] for i in range(16)]
def pair(x,y):
    return sum(x[i]*G[i][j]*y[j] for i in range(16) for j in range(16))
def plus(u,v,c=1):
    return [x+c*y for x,y in zip(u,v)]
def show(u):
    return " ".join(f"{x:+}*e_{i//4+1}{i%4+1}" for i,x in enumerate(u) if x)

def compute():
    print("det =",echelon(G)[2])
    small=[i for i in range(16) if i%4<3 and i//4<3]
    p,R,_=echelon([[G[i][j] for i in small] for j in small])
    assert len(p)==7
    rad=[]
    for j in range(9):
        if j not in p:
            v=row(small[j])
            for t,k in enumerate(p):
                assert R[t][j].denominator==1
                v[small[k]]=-int(R[t][j])
            assert all(not pair(v,row(i)) for i in small)
            print("radical",show(v))
            rad.append(v)
    v,w=rad
    for i,j in combinations(range(16),2):
        a,b=pair(v,row(i)),pair(v,row(j))
        c,d=pair(w,row(i)),pair(w,row(j))
        det=a*d-b*c
        if abs(det)==1:
            break
    else:
        raise ArithmeticError("No direct integral completion")
    r=[det*(d*x-c*y) for x,y in zip(row(i),row(j))]
    s=[det*(a*y-b*x) for x,y in zip(row(i),row(j))]
    print("chosen columns:",i//4+1,i%4+1,j//4+1,j%4+1)
    r=plus(r,v,-pair(r,r)//2)
    s=plus(s,w,-pair(s,s)//2)
    s=plus(s,v,-pair(r,s))
    print("r =",show(r))
    print("s =",show(s))
    x,y=row(0),row(1)
    x=plus(plus(x,v,-pair(x,r)),w,-pair(x,s))
    y=plus(plus(y,v,-pair(y,r)),w,-pair(y,s))
    print("x =",show(x))
    print("y =",show(y))
    basis=[v,r,w,s,x,y]
    A=[[pair(i,j) for i in basis] for j in basis]
    assert A==[[0,1,0,0,0,0],[1,0,0,0,0,0],[0,0,0,1,0,0],
               [0,0,1,0,0,0],[0,0,0,0,-2,1],[0,0,0,0,1,-2]]
    print("Gram =",A)
if __name__=="__main__":
    compute()
