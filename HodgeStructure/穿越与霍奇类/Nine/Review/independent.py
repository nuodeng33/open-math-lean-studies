"""Independent arithmetic checks for HodgeStructure notes 611-618, commit c9746fa06e61.
Run python3 independent.py (3.10 or later), standard library only. No external data.
This is not a proof of the geometric steps. Coordinates and conventions are in the notes.
"""
from collections import Counter, defaultdict
from itertools import combinations, product
from functools import cache
from math import gcd
if not __debug__: raise RuntimeError('checks must be enabled')
def mat(n, f):
    return tuple(tuple(f(i,j) for j in range(n)) for i in range(n))
def tr(A):
    return tuple(zip(*A))
def mul(A,B):
    return tuple(tuple(sum(x*y for x,y in zip(a,b)) for b in tr(B)) for a in A)
def scale(c, v):
    return tuple(c*t for t in v)
def add(*vs):
    return tuple(map(sum,zip(*vs)))
def minus(x,y):
    return add(x,scale(-1,y))
def eye(n):
    return mat(n,lambda i,j:int(i==j))
def diag(v):
    return mat(len(v),lambda i,j:v[i] if i==j else 0)
def det(rows):
    # Integer determinant by subset expansion. No division, pivots or floating point.
    dp={0:1}
    for row in rows:
        nxt=defaultdict(int)
        for mask, val in dp.items():
            if val:
                for j,x in enumerate(row):
                    bit=1<<j
                    if x and not mask&bit:
                        nxt[mask|bit]+=(-1)**((mask>>j).bit_count())*x*val
        dp=nxt
    return dp.get((1<<len(rows))-1,0)
GL=((1,0,0,-1),(0,1,1,0),(0,-1,1,0),(1,0,0,1))
GR=((1,0,1,0),(0,1,0,1),(-1,0,1,0),(0,-1,0,1))
def vertices(G):
    assert mul(G,tr(G))==diag((2,)*4)
    x,y,z,w=tr(G)
    a=add(x,scale(-1,y),scale(-1,z),w)
    b=add(x,scale(-1,y),z,scale(-1,w))
    assert not any(v%2 for v in a+b)
    a,b=(tuple(v//2 for v in row) for row in (a,b))
    assert abs(det((x,w,a,b)))==2
    assert y==minus(minus(x,a),b) and z==add(minus(w,a),b)
    c,d=minus(add(x,w),a),minus(minus(x,w),b)
    P,Q=(x,w,a,b),(y,z,c,d)
    S=diag((1,1,-1,-1))
    assert mul(mul(tr(P),S),P)==mul(mul(tr(Q),diag((-1,-1,1,1))),Q)
    h,k,l,m=add(w,b),minus(a,w),minus(x,b),minus(x,a)
    return [((),P),((),Q),((h,),(x,a)),((k,),(x,b)),((l,),(w,a)),
            ((m,),(w,b)),((h,m),()),((k,l),())]
L,R=map(vertices,(GL,GR))
def index(H):
    return gcd(*(det(tuple(tuple(h[k] for k in J) for h in H)) for J in comb(len(H))))
def components(side):
    return tuple(32**len(H)*index(H)**4 for H,V in side)
def choices(side):
    for t,(H,rows) in enumerate(side):
        for signs in product([1,-1],repeat=len(rows)):
            yield t,H,mat(4,lambda i,j:sum(s*v[i]*v[j] for s,v in zip(signs,rows)))
def wit():
    # Evaluate the bordered determinant polynomial at 0,+/-1,+/-2.
    # Its degree is at most 4. Recover the even and odd parts at i by interpolation.
    counts=Counter()
    ranks=defaultdict(int)
    for (i,H1,A),(j,H2,B) in product(choices(L),choices(R)):
        H=H1+H2
        def val(t):
            return det(tuple(add(a,scale(t,b))+tuple(h[j] for h in H)
                        for j,(a,b) in enumerate(zip(A,B)))+
                       tuple(h+(0,)*len(H) for h in H))
        y,p,m,q,n=map(val,(0,1,-1,2,-2))
        # even part at -1 on 0,1,4: 5/2,-5/3,1/6. odd part on 1,4: 5/3,-2/3.
        re=30*y-10*(p+m)+q+n
        im=10*(p-m)-2*(q-n)
        assert re%12==im%12==0
        nsq=(re//12)**2+(im//12)**2
        counts[nsq]+=1
        # Basis of the saturated kernel contributes |F|^2 / index(H)^4.
        # The number of fiber components above a pair of connected supports
        # is (index(H) / (index(H1)*index(H2)))^4 for C=E^2.
        assert index(H)%(index(H1)*index(H2))==0
        num=8**(4-len(H))*nsq
        assert num%index(H)**4==0
        ranks[i,j]+=num//(index(H1)*index(H2))**4
    assert sum(counts.values())==2500 and min(counts)==16
    print('612 | signed cases, min norm squared, number at minimum:',sum(counts.values()),min(counts),counts[16])
    return ranks
def subsets(rows):
    for i in range(1<<len(rows)):
        yield tuple(x for j,x in enumerate(rows) if (i>>j)&1)
@cache
def comb(k):
    return list(combinations(range(4),k))
signs=(1,-1,-1,1)
@cache
def wedge(xs):
    if len(set(xs))!=len(xs):return 0,()
    return (-1)**sum(x>y for j,y in enumerate(xs) for x in xs[:j]),tuple(sorted(xs))
def slots(left,right):
    # For a fixed slot, first d rows are point factors (t + mask*X).
    # A choice of b partners Y' contributes b rows (4t + 2X). The 4 t columns
    # must all be used. Output indices I,J thus satisfy |I|=d+b-4, |J|=b.
    # Regrouping four-letter point blocks across slots has even sign.
    d=len(left)+len(right)
    blocks=[[],[],[],[],[]]
    if d not in [3,4,5]:return blocks
    base=[(v,tuple(x if (s==1)==isleft else 0 for x,s in zip(v,signs)))
          for rows,isleft in ((left,True),(right,False)) for v in rows]
    for b in ({3:(1,),4:(0,1,2),5:(0,)}[d]):
        for J in comb(b):
            aug=base+[(scale(4,v),scale(2,v)) for j,v in enumerate(eye(4)) if j in J]
            for I in comb(d+b-4):
                val=det(tuple(v+tuple(u[i] for i in I) for v,u in aug))*(-1)**(b*(b-1)//2)
                if val:blocks[len(I)+b].append((val,I,J))
        if d==4 and b==0 and not blocks[0]:break
    return blocks
patterns=[v for v in product((0,2,4),repeat=4) if sum(v)<=4]
def poly(left,right,out):
    d=len(left)+len(right)
    if d not in (3,4,5):return
    B=slots(left,right)
    if not B[d%2]:return
    for pattern in (patterns if d==4 else [(1,)*4]):
        for parts in product(*(B[i] for i in pattern)):
            coeff=(-8)**d
            xs=()
            for s,(v,I,J) in enumerate(parts):
                coeff*=v*signs[s]**len(J)
                xs+=tuple(4*i+s for i in I)+tuple(16+4*j+(s^1) for j in J)
            sg,key=wedge(xs)
            out[key]+=sg*coeff
M=((1,1,-1,0),(1,-1,0,1),(-1,0,-1,1),(0,1,1,1))
expected=((-24,0,-10,6,6,-10,-4,36),(0,24,-6,10,10,-6,-36,4),
          (6,10,0,5,5,0,-2,4),(-10,-6,-5,0,0,-5,-4,2),
          (-10,-6,-5,0,0,-5,-4,2),(6,10,0,5,5,0,-2,4),
          (36,4,2,4,4,2,0,4),(-4,-36,-4,-2,-2,-4,-4,0))
def fourier(ranks):
    nl,nr=components(L),components(R)
    print('612-613 | component counts:',nl,nr,'pairs:',sum(nl)*sum(nr))
    assert mul(M,M)==diag((3,)*4)
    total=defaultdict(int)
    D=[[0]*8 for _ in range(8)]
    for i,(H,V) in enumerate(L):
        for j,(K,U) in enumerate(R):
            out=defaultdict(int)
            for a,b in product(subsets(V),subsets(U)):
                poly(H+a,K+b,out)
            assert out[()]>0
            assert 256*out[()]==nl[i]*nr[j]*ranks[i,j]
            for key,value in out.items():total[key]+=value
            # Pair degree 2 directly with Lambda, avoiding the derivative formula.
            pairing=sum(signs[p]*M[p][q]*signs[s]*out[(4*p+s,16+4*q+(s^1))]
                     for p,q,s in product(range(4),repeat=3))
            assert pairing%2**20==0
            D[i][j]=-pairing//2**20
    assert tuple(map(tuple,D))==expected
    Z={}
    for key,c in total.items():
        if c:
            denom=4*2**(8+len(key)//2)
            assert c%denom==0
            Z[key]=c//denom
    assert Z.pop(())==29696
    assert all(len(k)==4 for k in Z) and len(Z)==512
    print('613-614 | degree pairings match 64/64. Raw rank sum:',total[()])
    print('613-614 | normalized rank / total rank / degree-2 support / degree-4 support:',
          total[()]//1024,256*total[()],0,len(Z))

    print('612-613 | second rank computation agrees 64/64; min/max rank per component:',min(ranks.values()),max(ranks.values()))
    print('612-613 | total from component ranks:',sum(nl[i]*nr[j]*v for (i,j),v in ranks.items()))
    return D,Z
def closures(D):
    # Every closed subset of the directed grid. Right-side arrows are reversed.
    edges=[(6,2),(6,5),(3,7),(4,7)]+list(product((2,5),(0,1)))+list(product((0,1),(3,4)))
    masks=[m for m in range(256) if all((m>>a)&1 or not (m>>b)&1 for a,b in edges)]
    weight=[[sum(row[j] for j in range(8) if m>>j&1) for m in range(256)] for row in D]
    order=(6,2,5,0,1,3,4,7)
    reach=[[] for _ in range(8)]
    for a,b in edges:reach[b].append(a)
    selected=[0]*8
    counts=Counter()
    def rec(idx,total):
        if idx==8:
            counts[total]+=1
            return
        v=order[idx]
        needed=0
        for a in reach[v]:needed|=selected[a]
        for m in masks:
            if m&needed==needed:
                selected[v]=m
                rec(idx+1,total+weight[v][m])
    rec(0,0)
    assert sum(map(sum,D))==0 and max(counts)==0 and counts[0]==2
    print('613 | nontrivial closed sets / largest sum of d:',sum(counts.values())-2,max(c for c in counts if c))

def neg(A):
    return tuple(scale(-1,v) for v in A)
def matrices():
    # Construct all nine from their two-form coefficients, without signed perm tables.
    P=[]
    for k,(i,j,a,b,s) in enumerate(((1,0,2,3,1),(2,0,1,3,-1),(3,0,1,2,1),
                                    (1,0,2,3,-1),(2,0,1,3,1),(3,0,1,2,-1))):
        C={}
        for off in range(0,32,4):
            sign=-1 if k==3 and off>=16 else 1
            C[off+j,off+i]=sign
            C[off+a,off+b]=s*sign
        P.append(mat(32,lambda i,j:C.get((i,j),0)-C.get((j,i),0)))
    M1=diag(signs)
    M2=tuple(eye(4)[i^1] for i in range(4))
    M3=tuple(scale((-1)**i,eye(4)[i^2]) for i in range(4))
    for B in (M1,M2,M3):
        U=mul(M1,B)
        C={(4*i+s,16+4*j+(s^1)):U[i][j]*signs[s] for i,j,s in product(range(4),repeat=3)}
        P.append(mat(32,lambda i,j:C.get((i,j),0)-C.get((j,i),0)))
    return P
def diff(B,z):
    cols=[[(i,v) for i,v in enumerate(row) if v] for row in tr(B)]
    out=defaultdict(int)
    for idx,c in z.items():
        for j,old in enumerate(idx):
            for new,v in cols[old]:
                sig,key=wedge(idx[:j]+(new,)+idx[j+1:])
                out[key]+=sig*c*v
    return {k:v for k,v in out.items() if v}
def spin(z):
    P=matrices()
    J=P[0]
    gammas=[neg(mul(B,J)) for B in P[1:]]
    I=eye(32)
    assert mul(gammas[0],gammas[1])==neg(J)
    D=I
    for i,G in enumerate(gammas):
        assert mul(G,G)==(neg(I) if i<2 else I)
        for T in gammas[:i]:assert mul(G,T)==neg(mul(T,G))
        assert not diff(G,z)
        D=mul(D,G)
        for j,B in enumerate(P):
            C=tuple(add(v,w) for v,w in zip(mul(G,B),mul(B,tr(G))))
            goal=P[i+1] if j==0 else (J if j==i+1 else diag([0]*32))
            coeff=2 if j==0 or i>=2 else -2
            assert C==tuple(scale(coeff,x) for x in goal)
    assert mul(D,D)==I
    DJ=mul(D,J)
    assert mul(DJ,DJ)==neg(I)
    dz=diff(DJ,z)
    key=(9,21,22,23)
    assert dz[key]==33792 and len(dz)==928
    assert z[(20,21,22,23)]==-33792
    assert all(k not in z for k in [(8,9,22,23),(9,11,21,23),(9,10,21,22)])
    for xs in z:
        balance=[0]*4
        for x in xs:
            if x<16:balance[x%4]+=1
            else:balance[(x%4)^1]-=1
        assert len(set(balance))==1
    omega=defaultdict(int)
    for i,B in enumerate(P):
        pairs=[(j,k) for j,k in combinations(range(32),2) if B[j][k]]
        for a,b in combinations(pairs,2):
            sg,idx=wedge(a+b)
            omega[idx]+=sg*(1 if i<3 else -1)*B[a[0]][a[1]]*B[b[0]][b[1]]
    assert {k:-5632*v for k,v in diff(DJ,omega).items()}==dz
    print('614 | Lie derivatives vanish 8/8; equivariance 72/72; DJ terms / separator:',len(dz),dz[key])
    print('614 | ratio to DJ(omega) = -5632; slot balances verified on all 512 terms.')

# Consistency check for the ENTIRE character, without truncating the output.
# Conjugate exterior multiplication and contraction through the Fourier integral.
# Positions 0..15 are L, 16..31 are R. 'w' = wedge, 'i' = left contraction.
def original(side):
    out=defaultdict(int)
    for H,V in side:
        for subset in subsets(V):
            rows=H+subset
            minors=[]
            for I in comb(len(rows)):
                m=det(tuple(tuple(v[i] for i in I) for v in rows))
                if m:minors.append((I,m))
            for quad in product(minors,repeat=4):
                coef=(-8)**len(rows)
                indices=()
                for j,(I,m) in enumerate(quad):
                    coef*=m
                    indices+=tuple(4*i+j for i in I)
                sign,k=wedge(indices)
                out[k]+=sign*coef
    return {k:v for k,v in out.items() if v}
def operators(p,w):
    # Each returned operator is multiplied by 4 to avoid fractions.
    if p<16:
        s=signs[p//4]*(4 if w else 2)
        return [(p,w,s),(p+16,w,-s)]
    q=(p-16)^1
    s=-signs[q%4]*(1 if w else 8)
    return [(q,not w,s),(q+16,not w,s)]
def conjugate(B):
    # Generator is sum B[p,q] X_p d/dX_q. Put L before R via anticommutation.
    out=defaultdict(int)
    trace=0
    for p,q in product(range(32),repeat=2):
        if B[p][q]:
            for (i,w,a),(j,h,b) in product(operators(p,True),operators(q,False)):
                value=a*b*B[p][q]
                if i==j:
                    if w==h:continue
                    if not w:trace+=value
                if i<j or (i==j and w):out[i,w,j,h]+=value
                else:out[j,h,i,w]-=value
    assert trace==0
    return {k:v for k,v in out.items() if v}
def apply_one(xs,i,w):
    s=(-1)**sum(x<i for x in xs)
    if (i in xs)==w:return 0,()
    if w:return s,tuple(sorted(xs+(i,)))
    return s,tuple(x for x in xs if x!=i)
def fullcheck():
    left,right=map(original,(L,R))
    assert left==right and len(left)==346
    P=matrices()
    for T in P[1:]:
        B=neg(mul(T,P[0]))
        ops=conjugate(B)
        assert all(i//16==j//16 for i,w,j,h in ops)
        for side,group in enumerate((left,right)):
            out=defaultdict(int)
            for (i,w,j,h),v in ops.items():
                if i//16!=side:continue
                for xs,c in group.items():
                    a,k=apply_one(xs,j%16,h)
                    if a:
                        b,k=apply_one(k,i%16,w)
                        out[k]+=a*b*v*c
            assert not any(out.values())
    print('614 | full-character check via conjugation: 346 terms each, no mixed operators, 16/16 actions vanish.')

def verify_rows():
    x,w,a,b=eye(4)
    y,z,c,d=minus(minus(x,a),b),add(minus(w,a),b),minus(add(x,w),a),minus(minus(x,w),b)
    h=(add(w,b),minus(a,w),minus(x,b),minus(x,a))
    negrow=lambda v: scale(-1,v)
    assert abs(det((y,z,c,d)))==1
    # Check both contractions and the signs on retained factors before the isogeny.
    pairs=[[(w,negrow(b)),(y,c),(d,x),(z,negrow(a))],
           [(a,w),(y,d),(c,x),(z,b)],
           [(x,b),(z,c),(d,negrow(w)),(y,negrow(a))],
           [(x,a),(z,negrow(d)),(c,w),(y,negrow(b))]]
    for v,tests in zip(h,pairs):
        for u,t in tests:assert minus(u,t) in (v,negrow(v),(0,)*4)
    assert all(index((h[i],h[j]))==1 for i,j in combinations(range(4),2))
    # After the second pullback the two normals on the right are not primitive as a pair.
    assert components(L)==(1,1,32,32,32,32,1024,1024)
    assert components(R)==(1,1,32,32,32,32,16384,16384)
    print('611 | unimodular change, 16 restricted line identities and 6 primitive pairs verified.')

if __name__=='__main__':
    verify_rows()
    ranks=wit()
    D,Z=fourier(ranks)
    closures(D)
    spin(Z)
    fullcheck()
