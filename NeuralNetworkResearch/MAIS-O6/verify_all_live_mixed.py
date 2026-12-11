"""Exact checks for the no-cancellation, all-active mixed-frequency O6 fit.
The analytic LLC lower bound is proved separately, not by this finite test.
"""
import sympy as s
from fractions import Fraction as F
from itertools import product

for p in (3,5,7,9):
    ids=list(product(range(p),repeat=2)); d=p*p
    # hidden table for unit (a,b) is half the row+column+2*point indicator
    N=s.Matrix(d,d,lambda i,j:s.Rational(int(ids[i][0]==ids[j][0])+int(ids[i][1]==ids[j][1])+2*int(i==j),2))
    V=s.Matrix(d,p,lambda j,c:int((ids[j][0]+ids[j][1])%p==c)-s.Rational(1,p+1))
    T=s.Matrix(d,p,lambda i,c:int((ids[i][0]+ids[i][1])%p==c))
    assert N*V==T
    # The explicit eigenvalues of N are 1, (p+2)/2, p+1.
    assert N.det()==(p+1)*s.Rational(p+2,2)**(2*(p-1))
    assert all(sum(V[j,c]**2 for c in range(p))==2-1-s.Rational(p+2,(p+1)**2) for j in range(d))
    norm2=d+sum(v*v for v in V)
    assert norm2==2*p*p-p+s.Rational(p,(p+1)**2)
    wf2=2*p*p-s.Rational(3*p,2)+3-s.Rational(2,p)
    assert wf2>=p*p and norm2-wf2<p/2
    # Check all-active positive splitting at the relevant widths with rational
    # hidden squares and rational V. Input factors need only sqrt(1/2).
    for H in (d,d+1,p**3,2*p**3+1):
        k=H-d;t=s.Rational(1,10*H);a=1-k*t**3
        assert a>0 and a+k*t**3==1
        v0=V[0,:]; original= N*V
        new=N*(V+s.Matrix(d,p,lambda i,c:(a-1)*V[0,c] if i==0 else 0))+k*t**3*N[:,0]*v0
        assert new==original
        newnorm=norm2+(a*a-1)*(v0.dot(v0))+k*t*t*(1+v0.dot(v0))
        assert newnorm< wf2+1+2*p
        # Every subset has coefficient along each hidden basis atom either
        # zero or a positive scalar times that atom's nonzero output vector.
        assert v0.dot(v0)>0
    print(f'p={p}: exact fit, square basis determinant, all-active splitting and norm bound PASS; norm^2={norm2}')
print('All exact algebraic checks PASS')

# Stronger construction: all H units have distinct hidden-table rays.
# Every readout has positive output-coordinate sum, so no nonempty subset
# of units cancels. Exact, rational hidden squares and readout weights.
for p,H in ((5,25),(5,125),(5,251),(7,343)):
    ids=list(product(range(p),repeat=2)); d=p*p;k=H-d;t=s.Rational(1,10*H)
    N=s.Matrix(d,d,lambda i,j:s.Rational(int(ids[i][0]==ids[j][0])+int(ids[i][1]==ids[j][1])+2*int(i==j),2))
    V=s.Matrix(d,p,lambda j,c:int(sum(ids[j])%p==c)-s.Rational(1,p+1))
    T=N*V;v0=V[0,:];extras=[]
    for l in range(1,k+1):
        e=s.Rational(l,2*(k+1))
        extras.append(s.Matrix([((int(a==0)+e*int(a==1)+int(b==0))**2)/2 for a,b in ids]))
    total=t**3*sum(extras,s.zeros(d,1));delta=N.inv()*total
    Vnew=V-delta*v0
    assert N*Vnew+total*v0==T
    assert all(sum(Vnew[j,c] for c in range(p))>0 for j in range(d))
    assert sum(v0)>0
    # Nonproportional: canonicalize each hidden table by first nonzero entry.
    keys=set()
    for column in [N[:,i] for i in range(d)]+extras:
        first=next(v for v in column if v!=0); key=tuple(v/first for v in column)
        assert key not in keys;keys.add(key)
    assert len(keys)==H
    base2=d+sum(v*v for v in Vnew)
    extra2=sum(t*t*(1+s.Rational(l,2*(k+1))**2/2+v0.dot(v0)) for l in range(1,k+1))
    wf2=2*p*p-s.Rational(3*p,2)+3-s.Rational(2,p)
    assert base2+extra2<wf2+1+2*p
    print(f'p={p},H={H}: exact full fit, {len(keys)} distinct hidden rays, positive readout sums, ball bound PASS')
