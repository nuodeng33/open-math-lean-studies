"""Only the low shifts escape. All formulas keep the two free columns."""
from sympy import symbols, expand, Poly
from reflection_ratio import (X,A,B,C,D,H,k,l,F,G,J,P,p,V,L,n,out,pi,r,s,c,t,alpha,
                              h,X4,G4,T,corr)

# Degree-10 and degree-9 pivot checks before any substitution.
R={i:expand(pi(out,i).subs(t,0)) for i in [11,10,9,7,6,5,3]}
assert R[11]==expand(2*s*r+(k*s-c)*P[11])
assert not expand(R[10]-2*s*c+k*s**2-r**2).has(c)
assert not expand(R[9]-A*R[11]-2*r*c+l*s**2).has(c)
lead={11:0,10:0,9:-l,7:-A*l,6:-B*l-F,5:-C*l-G,3:-D*l-J+P[11]}
M={i:expand(eq.subs(c,c+k*s/2)) for i,eq in R.items()}
for i,val in M.items():
    assert Poly(val,s).degree()<=2 and val.coeff(s,2)==lead[i]
    assert not val.coeff(s,0).has(s)
slopes={i:val.coeff(s,1) for i,val in M.items()}
assert slopes[10]==expand((B+l)*P[11]+2*c-P[8])
for i,j in [(7,5),(6,4),(5,3),(3,1)]:
    assert slopes[i].diff(P[j])==-1
    assert all(not slopes[i].has(P[q]) for q in range(j) if q)
assert not slopes[9].has(P[5],P[4],P[3],P[1])
print('Remainder slopes with independent s,r: P5, P4, P3, P1 all have pivot -1.')

# Compare pi(P_*) to the actual quotient formula (including both extra columns).
beta=symbols("beta")
base=alpha*(h*X**3*V-X4*L)+alpha**2*X4*G4-alpha**3*X4**2
extra=(V-alpha*X4-beta)*((alpha*F-2*s)*X**2+(alpha*G-2*r)*X)
rhs=base-alpha*X4*n-beta*(L+n)+alpha*beta*h*X**3+extra
lhs=p-2*n*V+corr.subs(t,0)
raw=expand(lhs-rhs)
for i,anchor,ds,dr in [(6,F,1,0),(5,G,0,1),(3,J-P[11],B-l,A-k)]:
    q=expand(pi(raw,i))
    assert expand(q.diff(s)+alpha*ds)==0 and expand(q.diff(r)+alpha*dr)==0
    assert not q.has(c)
    want=anchor if i!=3 else J-alpha*h
    assert expand(q.diff(beta)-want)==0
    assert q.coeff(alpha,3)==pi(expand(X4**2),i)
    assert expand(q.subs({alpha:0,beta:0})-pi(p,i))==0
print('All three low quotient columns, including J-alpha*h, derived before taking leading terms.')
