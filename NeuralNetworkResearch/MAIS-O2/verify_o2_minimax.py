"""Exact rational checks for the O2 minimax/ambiguity theorems.
Finite tests verify identities and constants, not the universal proofs.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from random import Random


def dot(a, b):
    return sum((x*y for x,y in zip(a,b)), Q(0))


def solve(rows, rhs):
    n=len(rhs)
    a=[[Q(x) for x in row]+[Q(y)] for row,y in zip(rows,rhs)]
    for j in range(n):
        k=next((k for k in range(j,n) if a[k][j]),None)
        if k is None:return None
        a[j],a[k]=a[k],a[j]
        c=a[j][j]; a[j]=[x/c for x in a[j]]
        for k in range(n):
            if k!=j and a[k][j]:
                c=a[k][j];a[k]=[x-c*y for x,y in zip(a[k],a[j])]
    return tuple(row[-1] for row in a)


def lp(n, ineq, eq, objective, minimize=True):
    """Vertex enumeration of a small bounded rational LP (A x <= b)."""
    best=None
    for I in combinations(ineq,n-len(eq)):
        rows=eq+list(I)
        x=solve([a for a,b in rows],[b for a,b in rows])
        if x is None or any(dot(a,x)>b for a,b in ineq):continue
        value=dot(objective,x)
        if best is None or (value<best if minimize else value>best):best=value
    assert best is not None
    return best


def unit(n,j):return tuple(Q(int(i==j)) for i in range(n))
def neg(v):return tuple(-x for x in v)
def box(n):return [(unit(n,i),Q(1)) for i in range(n)]+[(neg(unit(n,i)),Q(0)) for i in range(n)]


def regret_primal(D):
    s=len(D[0]);n=s+1
    I=box(n)
    for row in D:I.append((tuple(-x for x in row)+(Q(-1),),-sum(max(x,0) for x in row)))
    return lp(n,I,[],unit(n,s))


def regret_dual(D):
    r=len(D);s=len(D[0]);n=r+s
    I=box(n)
    for j in range(s):
        I.append((tuple(row[j] for row in D)+tuple(-int(k==j) for k in range(s)),Q(0)))
    E=[((Q(1),)*r+(Q(0),)*s,Q(1))]
    c=tuple(sum(max(x,0) for x in row) for row in D)+(Q(-1),)*s
    return lp(n,I,E,c,minimize=False)


rng=Random(20261211)
count=0
for r,s in ((2,1),(2,2),(3,1),(3,2),(4,1)):
    for _ in range(12):
        D=[[Q(rng.randint(-6,6),6*s) for _ in range(s)] for _ in range(r)]
        assert regret_primal(D)==regret_dual(D),(D,regret_primal(D),regret_dual(D))
        count+=1
print('Exact independent common-regret primal/dual checks:',count)

for _ in range(35):
    r=rng.randrange(1,5);rad=[Q(rng.randrange(0,11),24) for _ in range(r)]
    n=r+1;I=box(n)
    for i,a in enumerate(rad):
        # 1-(1-a)p_i <= t
        I.append((tuple(-(1-a)*int(i==j) for j in range(r))+(Q(-1),),Q(-1)))
    E=[((Q(1),)*r+(Q(0),),Q(1))]
    value=lp(n,I,E,unit(n,r))
    z=sum(1/(1-a) for a in rad)
    p=[1/((1-a)*z) for a in rad]
    assert sum(p)==1 and value==1-1/z
    assert all(1-(1-a)*b==value for a,b in zip(rad,p))
print('Exact graph randomization center LP checks: 35')

# A legal one-variable margin class theta in [3/8,5/8].
# Profiles id, do(0), do(1), not. For every mixture, both endpoint
# regrets can be bounded by delta=1/8; convexity extends to the interval.
L=Q(3,8);H=Q(5,8);delta=Q(1,8);checked=0
for a,b,c in product(range(13),repeat=3):
    d=12-a-b-c
    if d<0:continue
    q=(Q(a,12),Q(b,12),Q(c,12),Q(d,12))
    def adv(theta):return dot(q,(2*theta-1,Q(-1),Q(1),1-2*theta))
    x,y=adv(L),adv(H)
    if x>=0 and y>=0:p=Q(1)
    elif x<=0 and y<=0:p=Q(0)
    else:
        nval=min(x,y);pval=max(x,y);p=pval/(pval-nval)
    for theta in (L,Q(7,16),Q(1,2),Q(9,16),H):
        z=adv(theta);assert max(z,0)-p*z<=delta
    checked+=1
assert H-L==Q(1,4) and (H-L)/2==delta
assert delta<Q(3,16)<H-L
print('Scalar diameter-versus-risk counterexample:',checked,'rational mixtures checked')

# Check exact midpoint-anchor separation for the full scalar interval.
for i in range(9):
    for j in range(i+1,9):
        x=L+Q(i,32);y=L+Q(j,32);beta=Q(4,5)
        d=y-x;mid=x+y-1
        anchor=-beta*mid/(1-beta)
        assert -1<=anchor<=1
        d1=beta*(2*x-1)+(1-beta)*anchor
        d2=beta*(2*y-1)+(1-beta)*anchor
        assert d1==-beta*d and d2==beta*d
        assert regret_primal([[d1],[d2]])==beta*d/2
print('Exact midpoint-anchor modulus checks: 36')

# Uniform extension of a grid policy by mixing with an optimal policy.
for a,b,c in product(range(1,8),repeat=3):
    d=Q(a,10);h=Q(b,10);r=min(Q(1),d+h);t=h/(d+h)
    assert (1-t)*r<=d and 0<=t<=1
print('Regret repair/coupling constant checks: 343')

# Verify the noisy-search progress rule on all nodes of a complete tree,
# extended by a short chain below each leaf. A correct membership test
# steps toward the target path; arbitrary failures decrease progress by <=1.
for depth in range(1,6):
    leaves=[''.join(x) for x in product('01',repeat=depth)]
    nodes=[''.join(x) for d in range(depth+1) for x in product('01',repeat=d)]
    nodes += [x+'c'*j for x in leaves for j in range(1,5)]
    for leaf in leaves:
        target=leaf+'c'*5
        def progress(x):
            p=0
            for a,b in zip(x,target):
                if a!=b:break
                p+=1
            return 2*p-len(x)
        for x in nodes:
            parent=x[:-1] if x else x
            children=[x+'0',x+'1'] if len(x)<depth else [x+'c']
            nxt=target[:len(x)+1] if target.startswith(x) else parent
            assert progress(nxt)==progress(x)+1
            assert all(progress(y)>=progress(x)-1 for y in [parent]+children)
            if progress(x)>=depth:assert x.startswith(leaf)
print('Noisy tree-search progress checks: all nodes at depths 1..5')
# Constants for three shifted grids, rational anchor rounding and regret.
assert Q(1,8)-Q(1,32)==Q(3,32)
assert Q(1,128)/Q(3,32)==Q(1,12)
assert 3*Q(1,12)==Q(1,4)
print('ALL EXACT CHECKS PASS')
