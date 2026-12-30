from fractions import Fraction as Q
from itertools import combinations
def b(i,j):return {(i,j):1,(j,i):-1}
def add(a,b,x=1):
    c=dict(a)
    for ij,v in b.items():c[ij]=c.get(ij,0)+x*v
    return {ij:v for ij,v in c.items() if v}
def mul(a,b):
    c={}
    for (i,j),x in a.items():
        for (a,k),y in b.items():
            if j==a:c[i,k]=c.get((i,k),0)+x*y
    return {ij:v for ij,v in c.items() if v}
def prod(l):
    c=I
    for a in l:c=mul(c,a)
    return c
def tr(c):return sum(c.get((i,i),0) for i in range(4))
I={(i,i):1 for i in range(4)}
e,f,u,v,w,z=[b(i,j) for i,j in [(0,1),(2,3),(0,2),(0,3),(1,3),(1,2)]]

def letters(d):
    theta=add(e,f,d)
    inv=add(add({},e,-1),f,Q(-1,d))
    assert mul(theta,inv)==I
    G=[mul(t,inv) for t in [u,w,v,z,add(e,f,-d)]]
    return G
def matrix_coefficients(A):
    R=[[Q(M.get((i//4,i%4),0)) for M in A]+[Q(i==j) for j in range(16)]for i in range(16)]
    for i in range(16):
        z=next(k for k in range(i,16) if R[k][i])
        R[i],R[z]=R[z],R[i]
        R[i]=[q/R[i][i] for q in R[i]]
        for j in range(16):
            if j!=i and R[j][i]:
                R[j]=[a-R[j][i]*b for a,b in zip(R[j],R[i])]
    return lambda M:[sum(row[16+4*i+j]*x for (i,j),x in M.items()) for row in R]
def integral(M):
    return all(Q(x).denominator%2 for x in M)
def scale(c,A):
    return add({},A,c)
def comm(A,B):
    return add(mul(A,B),mul(B,A),-1)
def calc(d):
    G=letters(d)
    W=[prod([G[i] for i in range(4) if k>>i&1]) for k in range(16)]
    a=matrix_coefficients(W)
    assert all(integral(a({(i//4,i%4):1})) for i in range(16))
    P=scale(Q(1,2),add(I,G[4]))
    Q0={(0,0):1}
    src=[(0,1,2,I),(1,0,1,I),(0,0,4,Q0)]

    for i,j,c,q in src:
        C=scale(c,q)
        for num,J in enumerate(G[:4]+[P]):
            if i!=j:
                D=scale(c,add(I,J,-1) if i==0 and num==4 else J)
            else:
                B={}
                for r in range(4):
                    U=W[15^(1<<r)]
                    num0=a(mul(comm(J,G[r]),q))[15]
                    den=a(mul(G[r],U))[15]
                    B=add(B,U,-num0/den)
                D=add(mul(J,C),B,-4)
            for k,X in enumerate(W):
                y=add(mul(mul(J,X),C),mul(X,D),-1)
                coords=a(y)
                assert integral([q*Q(2)**(((k.bit_count()+i)//2)-1-((l.bit_count()+j)//2)) for l,q in enumerate(coords)]),(i,j,num,k,coords)
                t0=mul(mul(G[num],X),C)
                assert integral([q*Q(2)**(((k.bit_count()+i)//2)-((l.bit_count()+j)//2)) for l,q in enumerate(a(t0))]),(i,j,num,k,'raw')
    trC=tr(prod([scale(c,q) for i,j,c,q in src[:2]]*3+[C]))
    spin=tr(prod([G[i] for i in (0,2,4,4,4,1,3)]))
    assert spin==Q(1,d*d)
    triangle=trC*spin/Q(256*d*d)
    print('d',d,'checked',3*5*16*2,'maps columns','trace',trC,'triangle',triangle)
for d in [1,3,5,7]:calc(d)
