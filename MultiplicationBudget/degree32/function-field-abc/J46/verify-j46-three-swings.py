"""J46. Four marked preimages protect a generic complete three-parameter square seam.
Strict finite-field certificate; --cross also checks sharpness at the J45 real cap.
"""
import sys
from pathlib import Path
from flint import fmpq as Q, fmpq_mpoly_ctx as CT, fmpq_mat as Mat
if not __debug__: raise RuntimeError('enable assertions')
tags=[i for i in range(31) if i not in (0,1,2,4)]
def bcmap(key):
    ctx=CT.get(['s'+str(i) for i in range(27)]+['X'],ordering='lex')
    s=ctx.gens()
    X=s[27]
    A,B,c4,chi,c2,c1,c0,d,f=s[:9]
    C=X**8+A*X**6+B*X**5+c4*X**4+chi*X**3+c2*X**2+c1*X+c0
    M=X**12+d*X**10+f*X**9+(chi+A*f+B*d-2*A*B)*X**7
    M+=sum(t*X**i for t,i in zip(s[9:17],(8,6,5,4,3,2,1,0)))
    q,u4,u2,u1=s[17:21]
    U=q*C+u4*X**4+u2*X**2+u1*X
    V=s[22]*X**4+s[23]*X**2+s[24]*X+s[25]
    if key=='B':
        U+=s[21]
        Y=C*(M*M-U*U)+V*(M+U)+s[26]*C
    else:
        assert key=='C'
        Y=C*(M*M-U*U+s[21]*C+V)+s[26]*M
    hp=chi-A*(f-B)-B*(d-A)+2*(d-A)*(f-B)
    rx=CT.get(['s'+str(i) for i in range(27)],ordering='lex')
    def coeff(P,i=0):
        return rx.from_dict({m[:-1]:v for m,v in P.to_dict().items() if m[-1]==i})
    assert not coeff(Y,31) and coeff(Y,32)==1
    return [coeff(Y,i) for i in tags],[coeff(g) for g in (hp,q,B)]


Brow=[1,1,1,0,1,0,0,0,0,0,0,0,0,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-2,-2,-2,-2]
Bcol=[2,2,2,2,1,1,1,2,2,2,1,1,1,1,1,1,1,1,1,1,1,0,0,0,0,0,-1]
Crow=[0,0,0,0,0,0,0,-1,0,-1,-1,-1,-1,-1,-1,-1,-1,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2]
Ccol=[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,1,1,1,1,0,0,0,0,0]
for key,row,col,idx in [('B',Brow,Bcol,[14,15,21]),('C',Crow,Ccol,[14,15,21,22,23,24,25,25])]:
 f,_=bcmap(key)
 J=[[g.derivative(j) for j in range(27)] for g in f]
 H=[]
 for i,rr in enumerate(J):
    ar=[]
    for j,h in enumerate(rr):
        D=row[i]+col[j]
        terms={}
        for v,c in h.to_dict().items():
            k=sum(v[a] for a in idx)
            assert k<=D
            if k==D:terms[v]=c
        ar.append(h.context().from_dict(terms))
    H.append(ar)
 assert sum(row)+sum(col)==(13 if key=='B' else 10)
 assert min(row)==-2 and min(col)==(-1 if key=='B' else 0)
 assert all(col[i]>0 for i in [0,1,3,7,8,17])
 weak={j for j in range(27) if col[j]+idx.count(j)<1}
 for g in f:
    for v in g.monoms():
        assert sum(v[j] for j in weak)<=1
        if key=='B' and v[26]:assert sum(v)<=2
 print(key,'raw weighted bound',sum(row)+sum(col),'scaled Hessian test passed')
 if key=='B':BH=H

I0=[tags.index(i) for i in (3,5,6,8,11,13,14,15,16,21,22,23,24,25,26)]
J0=[i for i in range(27) if any(BH[k][i] for k in I0)]
W=[[BH[i][j] for j in J0] for i in I0]
def rank(W):
    i=0
    while W and any(any(r) for r in W):
       ix=[(len(v),sum(bool(t[n]) for t in W)*sum(bool(x) for x in row),m,n) for m,row in enumerate(W) for n,v in enumerate(row) if v]
       _,_,m,n=min(ix)
       p=W.pop(m);q=p[n]
       W=[[q*u-row[n]*v if row[n] else u for j,(u,v) in enumerate(zip(row,p)) if j!=n] for row in W]
       i+=1
    return i
assert len(J0)==15 and rank(W)==13
print('B leading submatrix 15 x 15 rank 13; determinant degree <=11.')

# A pair map, before the prefix equation is imposed.
Arow=[1]*6+[0,1]+[0]*8+[-1]*10
Acol=[0]*5+[1]*10+[-1]+[0]*6+[1,0,1,1]
assert len(Arow)==len(Acol)==26 and sum(Arow)+sum(Acol)==9
for i,r in enumerate(Arow,1):
    for j,c in enumerate(Acol):
        k=i-(j if j<15 else j-15)
        if j<15 and k in list(range(11))+[12]:assert r+c>=int(k in (1,2))
        if j>=15 and k in list(range(7))+[8]:assert r+c>=int(k==0)
print('T26 degree bound 9; scaled inverse weights checked.')

from flint import nmod_mat as NM, nmod_poly as NP
prime=1009
def deg(d):
    return [(i,j,d-i-j) for i in range(d+1) for j in range(d-i+1)]
def upto(d):
    return [e for k in range(d+1) for e in deg(k)]
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def mjet(t):
    a,b,c,d,f,q,u,v,w,z,m8,m6,m5,m4,m3,m2,m1,m0=t
    assert q==1
    C=[2*a,2*b,a*a+2*c,2*a*b,b*b+2*a*c,2*b*c,c*c]
    X=NP([0,1],prime)
    V=(X**4+a*X**2+b*X+c)**2
    def fill(x,y,z):
        U=q*V+u*X**4+v*X**2+w*X+z
        M=X**12+d*X**10+f*X**9+(2*a*f+2*b*d-6*a*b)*X**7+m8*X**8+m6*X**6+m5*X**5+m4*X**4+m3*X**3+x*X**2+y*X+m0
        rem=[(M*X**j)%U for j in range(7)]
        A=NM([[P[i] for P in rem] for i in range(1,8)],prime).det()
        return A
    ctx=CT.get(['x','y','z'],ordering='lex')
    x,y,z=ctx.gens()
    J=[]
    comm=C+[d,f,m8,m6,m5,m4,m3,x,y,m0]
    for sg in (1,-1,0):
      vv=comm+([sg*q,sg*u,sg*v,sg*w,sg*z]+[0]*5 if sg else [q,u,v,w,-2*q*z,-2*u*z,-2*v*z,-2*w*z,-z*z,0])
      vv=[e+0*x for e in vv]
      ff=bcmap('B' if sg else 'C')[0]
      J.append([[p.derivative(i).compose(*vv).to_dict() for i in range(27)] for p in ff])
    assert all(c.q==1 and sum(m)<=11 for Jk in J for r in Jk for g in r for m,c in g.items())
    rows=upto(11)
    W=[];Y=[]
    for i,j,k in rows:
       powers={e:pow(i,e[0],prime)*pow(j,e[1],prime)*pow(k,e[2],prime)%prime for e in rows}
       W.append(list(powers.values()))
       Y.append([fill(i,j,k)]+[NM([[sum(int(a)*powers[e] for e,a in g.items())%prime for g in r] for r in h],prime).det() for h in J])
    Z=NM(W,prime).solve(NM(Y,prime)).transpose().tolist()
    out=[{e:int(a) for e,a in zip(rows,z) if a} for z in Z]
    print('degrees',[max(map(sum,P)) for P in out], 'support',[len(P) for P in out])
    assert [max(map(sum,P)) for P in out]==[9,11,11,10]
    assert [len(P) for P in out]==[141,325,325,201]
    return out
t0=[1,-1,2,4,2,1,1,4,5,2,-1,1,0,2,3,-1,2,5]

def nonzero():
    p,v,k=map(Q,[-10,43,-3])
    A=1+k/(2*v);B=-7+k/(2*p);chi=-6+3*(A-B)+2*A*B
    hp=chi-A*(-3-B)-B*(3-A)+2*(3-A)*(-3-B)
    hl=chi-4*A-2*B+16
    ld=chi+A-B-2
    assert p*v*k*hp*hl*ld
nonzero()

import numpy as np
from scipy.sparse import csr_matrix
def dense(m):return np.asarray(m.tolist(),dtype=np.int64)
def fmat(m):return NM(m.tolist(),prime)
def pivots(m):
    N,r=m.rref()
    return [next(j for j in range(m.ncols()) if N[i,j]) for i in range(r)]
def reduce(P,extra):
    # Incremental quotient dictionary. Columns indexed by the chosen standard list.
    if max(map(sum,extra))>11:raise ValueError()
    ids=upto(28);loc={e:j for j,e in enumerate(ids)}
    assert len(ids)==4495
    R=np.zeros((len(ids),990),dtype=np.int64)
    places=[]
    for d in range(29):
       monos=deg(d);offset=loc[monos[0]];tail=offset+len(monos)
       if d<9:
           places.extend(monos)
           R[offset:tail,offset:tail]=np.eye(len(monos),dtype=np.int64)
           continue
       rpos=[];idx=[];val=[]
       count=0
       for h in P:
         for mon in deg(d-max(map(sum,h))):
            for e,a in h.items():
                rpos.append(count);idx.append(loc[add(mon,e)]);val.append(a)
            count+=1
       allr=csr_matrix((val,(rpos,idx)),shape=(count,tail),dtype=np.int64)
       G=fmat(allr[:,offset:].toarray())
       ip=pivots(G.transpose());jp=pivots(G)
       assert len(ip)==len(jp)
       used=set(jp)
       F=[j for j in range(len(monos)) if j not in used]
       start=len(places);places.extend(monos[j] for j in F)
       assert len(places)<=990
       A=allr[ip,:]
       W=np.empty((len(ip),len(places)),dtype=np.int64)
       W[:,:start]=A[:,:offset]@R[:offset,:start]
       W[:,start:]=A[:,[offset+j for j in F]].toarray()
       W=-W%prime
       X=fmat(A[:,[offset+j for j in jp]].toarray()).solve(fmat(W))
       R[[offset+j for j in jp],:len(places)]=dense(X)
       R[[offset+j for j in F],range(start,len(places))]=1
    print('leading: rank',len(jp),'of',len(monos),'basis',len(places))
    assert len(jp)==len(monos)==435 and len(places)==990
    # Reduced multiplication for x,y,z in the selected basis.
    lin=deg(1)
    B=[fmat(R[[loc[add(e,w)] for e in places]]) for w in lin]
    out={places[0]:sum(a*R[loc[e]] for e,a in extra.items())%prime}
    for d in range(1,28):
       for j,w in enumerate(lin):
          nodes=[e for e in places if sum(e)==d and e not in out and all(t>=k for t,k in zip(e,w))]
          if not nodes:continue
          V=NM([[int(x) for x in out[tuple(t-k for t,k in zip(e,w))]] for e in nodes],prime)
          vals=dense(V*B[j])
          for e,row in zip(nodes,vals):out[e]=row
    assert len(out)==990
    W=NM([list(map(int,out[e])) for e in places],prime)
    assert int(W.det())==872
    print('multiplication by fourth form: 990 x 990, det 872 mod 1009')
    return W

def at_cap(D):
    G=D['schur'];R=D['R'];M=D['M'];U=D['U'];X=D['X'];col=D['col'];A=D['MatR']
    def ext(M,U):
        return A([[M[i-j] if i>=j else R(0) for j in range(8)]+
                  [-U[i-j] if i>=j else R(0) for j in range(11)] for i in range(1,20)])
    b,r,l=G(ext(M,U))
    assert b.contains(0)
    J=[[(col(l).transpose()*g*col(r))[0,0] for g in [ext(X**2,0*X),ext(X,0*X),ext(0*X,X**0)]]]
    for a,(k,u) in zip([1,-1,0],D['sources'](D['root'])):
        _,r,l=G(D['jac'](k,u))
        def der(j):
            d=[[D['packed'](e.derivative(j)) for e in row] for row in D['D'][k]]
            return (col(l).transpose()*D['mat'](d,u)*col(r))[0,0]
        dz=a*der(21) if a else -2*sum(v*der(i) for i,v in enumerate([1,1,4,5,2],21))
        J.append([der(14),der(15),dz])
    signs=[D['sign'](A(J[:i]+J[i+1:]).det()) for i in range(4)]
    assert signs==[-1,1,1,1]
    print('all triple derivative signs at J45:',signs)

A,B,F,C=mjet(t0)
reduce([A,B,C],F)
print('No projective common zero at the test parameter mod 1009. Generic algebraic certificate passed.')
if '--cross' in sys.argv:
    import runpy,hashlib
    name='verify-j45-joint-cap.py'
    here=Path(globals().get('__file__','.')).resolve().parent
    options=[here.parent/'J45'/name,here.parent/'publishJ45'/name,Path.cwd().parent/'publishJ45'/name,here/name]
    if '--j45' in sys.argv:
        options=[Path(sys.argv[sys.argv.index('--j45')+1])]
    file=next(p for p in options if p.is_file())
    assert hashlib.sha256(file.read_bytes()).hexdigest()=='9a71349760dc8f2b990377fbac2fc06e76d7d5d337bfe54103105b8e455f1ac1'
    D=runpy.run_path(str(file))
    for key in ('B','C'):
        assert bcmap(key)==D['forms'][key]
    at_cap(D)
    print('Three-swing necessity near the four-fold cap checked. No conclusion for all targets.')
