"""MF25 J04: a definite fold giving a high open set with ALL four low slots.
Python 3.11+, python-flint 0.9.0. No external files in default mode.
--cross requires the pinned synthesis directory on PYTHONPATH.
"""
import sys
from itertools import combinations
if not __debug__: raise RuntimeError('assertions must be enabled')
from flint import fmpq as Q,fmpq_poly as P,fmpq_mat as Mat
x0=list(map(Q,[-1,-2,-1,2,-1,-2,1,1,2,2,Q(-55,4),-2,1,2,-2,0,0,1,-2,Q(-169111,14),Q(-83822,7),Q(-249379,42),0,0,0]))

def values(x):
    C=P(x[:7]+[0,1])
    L=P(x[7:10]+[0,1])
    T=P(x[10:13]+[x[24],x[13],x[23],x[22]])
    U=x[14]*C+P([0,x[15],x[16],0,x[17]])
    V=x[18]*C+P([0,x[19],x[20],0,x[21]])
    M=C*L+T
    assert M[7]==C[3]+C[6]*M[9]+C[5]*M[10]-2*C[6]*C[5]
    return C,L,T,U,V,M


def gate(x):
    C,L,T,U,V,M=values(x)
    return C*(M*M-U*U+V)


def six_products(x,w,b):
    C,L,T,U,V,M=values(x)
    k,l=L[2],L[1]
    A,B,chi=C[6],C[5],C[3]
    h=chi-A*l-B*k+2*k*l
    assert h and U[8]
    X=P([0,1])
    X2=X*X
    X4=X2*X2
    z=A*B/4-chi/2
    V3=(X4+(A/2+1)*X2+(B/2+z)*X)*(X4+(A/2-1)*X2+(B/2-z)*X)
    def epart(F):
        assert F.degree()<=4 and not F[3]
        return F[0]+F[1]*X+F[2]*X2+F[4]*X4
    assert C==V3+epart(C-V3)
    p4=(l*T[6]+k*T[5]-T[3])/h
    p2,p1=T[6]-(k-A)*p4,T[5]-(l-B)*p4
    V4=(C+p4*X4+p2*X2+p1*X)*L
    assert M==V4-p4*C+epart(M-V4+p4*C)
    V5=(M+U)*(M-U)
    V6=C*(V5+V+w-b*L)
    assert V6+b*M==gate(x)+w*C+b*T


assert x0[3]-x0[6]*x0[8]-x0[5]*x0[9]+2*x0[8]*x0[9]==12
assert x0[14]==-2 and not any(x0[22:])
for direction in ((0,0,0),(1,0,0),(0,1,0),(0,0,1),(3,-7,8)):
    six_products(x0[:22]+list(direction),Q(-13,7),Q(23,11))
print('h=12, q=-2; raw gates tested on all three coordinate axes and theta=0')


def pd(v):
    # Extract coefficients z,z^2 of a polynomial of degree <=5.
    y=[gate([c+i*d for c,d in zip(x0,v)]) for i in range(-3,4)]
    d=(45*(y[4]-y[2])-9*(y[5]-y[1])+y[6]-y[0])/60
    a=(16*(y[4]+y[2])-y[5]-y[1]-30*y[3])/24
    return d,a

# Rows are input directions. The last output column is the Y_7 label.
G=list(range(9,31))+[7]
rows=[pd([int(i==j) for i in range(25)])[0] for j in range(25)]
J=Mat([[r[i] for i in G] for r in rows])
A=Mat([r[:22] for r in J.tolist()[:22]])
M=Mat([r[:22] for r in J.tolist()[22:]])
b=Mat([[r[22]] for r in J.tolist()[:22]])
print('H0',[gate(x0)[i] for i in G])
print('det',A.det(),'rank',J.rank())
assert A.det()==-1816242683904 and J.rank()==22
L=Mat((-A.inv()*b).tolist()+[[1]])
assert J*L==Mat(25,1)
assert L[18,0]==9766
print('conormal at Y27',L[18,0])
K=[k+[int(i==j) for j in range(3)] for i,k in enumerate((-M*A.inv()).tolist())]
assert Mat(K)*J==Mat(3,23)
# Kernel is normalized by its three theta coordinates.
def normal(v):
    dx,quadratic=pd(v)
    assert not any(dx[i] for i in G)
    return sum(L[j,0]*quadratic[i] for j,i in enumerate(G))
Q0=[normal(v) for v in K]
S=[[Q0[i] if i==j else 0 for j in range(3)] for i in range(3)]
for i,j in combinations(range(3),2):
    S[i][j]=S[j][i]=(normal([a+b for a,b in zip(K[i],K[j])])-Q0[i]-Q0[j])/2
expected=[Q(50097519397,501645312),Q(13328227618219429,33373459316736),
          Q(263734175462175109061,79295339336564736)]
for k in range(1,4):
    det=Mat([r[:k] for r in S[:k]]).det()
    print('minor',k,det)
    assert det==expected[k-1] and det>0

if '--cross' in sys.argv:
    import tail_signs as old
    # Rebuild the upstream ordered chart, not the gate() routine.
    def chart(x,w=0,beta=0):
        c=list(x[:7])+[0,1]
        ell=list(x[7:10])+[0,1]
        t=[x[10],x[11],x[12],x[24],x[13],x[23],x[22]]
        m=old.add(old.mul(c,ell),t)
        flag=c[6::-1]+[m[i] for i in (10,9,8,6,5,4,3,2,1,0)]
        v=flag+[x[14],x[17],x[16],x[15],x[18],x[21]-beta,x[20]-beta*x[9],
                x[19]-beta*x[8],w-beta*x[7],beta,0,0,0,0]
        return P(old.output(v,-1))
    directions=[[int(i==j) for i in range(25)] for j in range(25)]+K
    directions+=[[s+t for s,t in zip(K[i],K[j])] for i,j in combinations(range(3),2)]
    interp=Mat([[i**j for j in range(6)] for i in range(6)]).inv()
    for v in directions:
        fs=[chart([a+i*b for a,b in zip(x0,v)]) for i in range(6)]
        for j,dy in enumerate(pd(v),1):
            assert sum((interp[j,i]*fs[i] for i in range(6)),P([]))==dy
    for theta in ((0,0,0),(0,1,2),(1,-3,8)):
        x=x0[:22]+list(theta)
        c,_,t,_,_,_=values(x)
        assert chart(x,-3,7)==gate(x)-3*c+7*t
    print('upstream ordered C: 31 directions, both derivatives and shifted readouts match')
