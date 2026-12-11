"""Exact rational checks for the O3 global-criteria extension.
No numerical global search; proofs of the universal claims are in the note.
"""
from fractions import Fraction as Q
from itertools import combinations, product


def dot(x, y):
    return sum((a*b for a, b in zip(x,y)), Q(0))


def add(x, y):
    return tuple(a+b for a,b in zip(x,y))


def sub(x, y):
    return tuple(a-b for a,b in zip(x,y))


def mul(c, x):
    return tuple(c*a for a in x)


def sq(x):
    return dot(x,x)


def solve2(a,b,c,d,e,f):
    det=a*d-b*c
    if not det:
        return None
    return ((e*d-b*f)/det,(a*f-e*c)/det)


def active_cost(U,y,lam):
    """Enumerate independent nonnegative active supports in dimension two."""
    for n in range(min(2,len(U))+1):
        for J in combinations(range(len(U)),n):
            A=[U[j] for j in J]
            b=[dot(u,y)-lam for u in A]
            if n==0:
                z=()
            elif n==1:
                z=(b[0],)  # unit column
            else:
                g=dot(A[0],A[1]);z=solve2(Q(1),g,g,Q(1),*b)
                if z is None:continue
            if any(t<0 for t in z):continue
            fit=(Q(0),Q(0))
            for t,u in zip(z,A):fit=add(fit,mul(t,u))
            r=sub(y,fit)
            if any(dot(u,r)>lam for u in U):continue
            val=sq(y)/2-dot(b,z)/2
            assert val==sq(r)/2+lam*sum(z)
            return val,r
    raise AssertionError(('no independent KKT support',U,y,lam))


def dual_projection(U,y,lam):
    """Independent planar geometric projection: interior, edges, vertices."""
    candidates=[y]
    for u in U:
        candidates.append(sub(y,mul(dot(u,y)-lam,u)))
    for u,v in combinations(U,2):
        r=solve2(u[0],u[1],v[0],v[1],lam,lam)
        if r is not None:candidates.append(r)
    feasible=[r for r in candidates if all(dot(u,r)<=lam for u in U)]
    assert feasible
    r=min(feasible,key=lambda w:sq(sub(y,w)))
    return dot(y,r)-sq(r)/2,r


e1=(Q(1),Q(0)); e2=(Q(0),Q(1)); v=(Q(3,5),Q(4,5)); w=(Q(3,5),-Q(4,5))
rays=[e1,e2,mul(-1,e1),mul(-1,e2),v,w,mul(-1,v)]
count=0
for U in list(combinations(rays,2))+[(e1,e1),(e1,e1,e2),(e1,e2,v),(e1,w,mul(-1,e2)),(e1,),()]:
    assert all(sq(u)==1 for u in U)
    for y in product(map(Q,[-2,-1,0,1,2]),repeat=2):
        for lam in [Q(1,3),Q(1),Q(3,2)]:
            L,r=active_cost(U,y,lam);M,s=dual_projection(U,y,lam)
            assert (L,r)==(M,s),(U,y,lam,L,M,r,s)
            # Residual norm <= lambda iff radial cost attained: the datum
            # is subthreshold, or a positive multiple of some atom.
            radial=sq(y)<=lam*lam or any(dot(u,y)>0 and dot(u,y)**2==sq(y) for u in U)
            assert (sq(r)<=lam*lam)==radial
            count+=1
print('Independent exact KKT / dual projection / radial equivalence checks:',count)

# Redundant atom replacement in a concrete non-radial code problem.
old=active_cost((e1,e1),e2,Q(1,2))[0]
assert old==active_cost((e1,),e2,Q(1,2))[0]
assert active_cost((e1,e2),e2,Q(1,2))[0]<old

# New rare-ray family: verify exact support probabilities, every rate,
# and squared inner products for normalized binary support vectors.
for t,k in [(2,2),(3,2),(2,3),(5,4),(8,2),(10,5)]:
    m=1+t*k;n=1+t*(k-1);a=Q(1,2**(m+3));b=Q(1,4*t*t*(k-1));s=(t-1)*b
    total=t*b+t*(k-1)*s;c=(1-a-total)/t
    groups=[tuple(range(1+g*(k-1),1+(g+1)*(k-1))) for g in range(t)]
    law={(0,):a}
    atom_supports=[{i} for i in range(n)]
    for g,J in enumerate(groups):
        for j in J:law[(j,)]=s
        law[(0,)+J]=b;law[(n+g,)]=c
        atom_supports.append({0,*J})
    assert len(atom_supports)==m and sum(law.values())==1
    assert min(law.values())==a and max(map(len,law))==k
    marginal=[sum(p for J,p in law.items() if i in J) for i in range(m)]
    assert min(marginal)>=Q(1,4*m)
    ratio=max(sum(p for J,p in law.items() if i in J and j in J)/marginal[i] for i in range(m) for j in range(m) if i!=j)
    assert ratio==Q(1,t)
    coh2=max(Q(len(A&B)**2,len(A)*len(B)) for A,B in combinations(atom_supports,2))
    assert coh2==Q(1,k)
    assert max(Q(int(0 in A),len(A)) for A in atom_supports[1:])==Q(1,k)
    print('Rare-ray family:',t,k,'m=',m,'mu^2=',coh2,'r=',ratio,'minimum rate=',min(marginal))

# Exact constants in the Gaussian noisy, k=1, orthogonal counterexample.
# If recovering to 1/200, each atom is at most 1/10 from its target.
assert -Q(1,10)+Q(199,200)/8>0
assert Q(199,200)-Q(1,80)>0
# Half-space normal norm <9/8. Event center (1,-1/3), radius 1/24.
assert 1+Q(1,64)<Q(9,8)**2
assert -Q(5,24)+Q(9,8)/24==-Q(31,192)
assert Q(31,192)/Q(9,8)>Q(1,8)
assert Q(1,3)+Q(1,24)==Q(3,8)
assert Q(1,24)**2/Q(512)==Q(1,294912)
# Comparator inverse norm <3 and l1 code mass <5||y||.
assert Q(3,4)<Q(8,9)**2
assert 18<25
assert 15+Q(5,4)+2*Q(1,20)**2<19
# Strict comparison for all sigma<=1/20:
# exp(7/(128 sigma^2)) > 2^21 > 19*294912*sigma^2.
assert Q(7,128)*400>21
assert 2**21>Q(19*294912,400)
print('Noise/penalty obstruction: all rational constants PASS')

# Verify a nontrivial occupancy expression for the radial finite-ray case.
# Three essential rays with masses 1/4, 1/4, 1/4 and ignored mass 1/4.
p=[Q(1,4)]*4
for N in range(1,6):
    direct=sum(Q(1,4)**N for draw in product(range(4),repeat=N) if {1,2,3}<=set(draw))
    ie=sum((-1)**(3-j)*sum(p[i] for i in (0,)+J)**N for j in range(4) for J in combinations([1,2,3],j))
    assert direct==ie
print('Radial occupancy probability / inclusion-exclusion: PASS')
print('ALL EXACT CHECKS PASS')
