"""J40, exact characteristic zero. Uses pinned synthesis identities only.
The auxiliary rank certificate here is not an msolve run or a modular lift.
"""
import sys
from hashlib import sha256
if not __debug__:raise RuntimeError("enable assertions")
import reflection_octic_rank as H
from reflection_octic_rank import *
import reflection_octic_pencil as OCP
import reflection_octic_scales as OS
import reflection_octic_constant_pole as OC
import reflection_octic_alpha_pole as OA
from contextlib import redirect_stdout
from io import StringIO
with redirect_stdout(StringIO()):B1=OS.group(OS.corners('B1'))
P=[B1[k].subs({10:0,15:0})-z for k,z in enumerate(d00)]
ref=[(3*t-12),O,O]
R1=OCP.cross(M[1],ref)
R2=OCP.cross(M[2],ref)
J=OCP.dot(M[2],R1)
for name,digest in [
('reflection_free_rows','e2daf5170368371fa396da1669237980c77972e7772c5dc06a85e74b72437ab7'),
('reflection_octic_pencil','866b4977a0f961d4172828066895f4ec7d6c378a1b4cce97f1c5f9a3a854dfaf'),
('reflection_octic_rank','9227ba46eb9960977a741b2202e143dfbe9284c81b0183faff25cf15932b9cfc'),
('reflection_octic_scales','7efdc84b3dff5d0b5e10767c58a6555c3a323f8dc52592f39b198abf3040e02e'),
('reflection_octic_alpha_pole','b5f4cdf39944335fe1b94828bf1e295d36d4c3ffc696da0e17994a1c3a9665d6'),
('reflection_octic_constant_pole','347d426fa828b3e7452813f88b52cc025278161891b05efb184568d8c6069a24')]:
    assert sha256(Path(sys.modules[name].__file__).read_bytes()).hexdigest()==digest
OCP.check_shape()
assert 3*P1[4].derivative(7).derivative(12)==-x
assert 6*P1[0].derivative(12)==-(x*x+6*x+6)
assert all(not p0.derivative(6) for p0 in OCP.Et[4:])
assert (OCP.D[0]-c).subs({0:0,1:0,2:0,3:0,**{ii:0 for ii in range(10,41)}})==3*t

import itertools
def cone(strict,weak):
    def dot3(x,y):return sum(i*j for i,j in zip(x,y))
    R=[]
    for u0,v0 in itertools.combinations(strict+weak,2):
        for s0 in [1,-1]:
            z=tuple(s0*(u0[k-2]*v0[k-1]-u0[k-1]*v0[k-2])for k in range(3))
            if any(z) and all(dot3(r0,z)>=0 for r0 in strict+weak):R.append(z)
    assert R and all(any(dot3(r0,z)>0 for z in R) for r0 in strict)
    def lead(p0,wt):
        def keep(m0):
            r0,_,e0,f0=OS.weight(m0,False)
            vec=tuple(ii-jj for ii,jj in zip((r0,e0,f0),wt))
            vv=[dot3(z,vec) for z in R];assert min(vv)>=0,(vec,m0)
            return all(any(dot3(d0,z)>0 for z,h0 in zip(R,vv) if h0==0)for d0 in strict)
        return ctx.from_dict({m0:k0 for m0,k0 in p0.to_dict().items() if keep(m0)})
    return lead
def ws(pre):
    return [(ii,p0) for ii,p0 in enumerate(pre)]
sto=[(1,0,0),(0,1,0),(0,0,1)]
weak=[(6,-1,0),(7,0,-1),(0,-1,2),(3,2,-1)]
lt=cone(sto+[(-5,1,1)],weak)
for idx in OCP.mixed:
    z=lt(OCP.Et[idx],(5,0,0))
    assert z==n*P1[idx].derivative(12),(idx,str(z)[:120])
ge=cone(sto,weak+[(5,-1,-1)])
for idx in range(11):
    ig=idx not in OS.odd;ih=idx not in OS.even
    v1=ge(OCP.Et[idx],(0,int(ig),int(ih)))
    want=P1[idx]
    if ig:want+=P[(OS.even+OCP.mixed).index(idx)]
    if ih:want-=w*OS.swap(P[(OS.odd+OCP.mixed).index(idx)])/8
    assert v1==want,(idx,str(v1-want)[:250])


for j0,(ineq,pt,zz) in enumerate([((2,-1,0),(3*t-12)*a+f+s,5*a),((3,0,-1),(3*t-12)*b+g+r,5*b)]):
    test=cone(sto+[ineq],weak+[(5,-1,-1)])
    den=(0,1-j0,j0)
    assert test(OCP.D[2-j0],den)==pt+(-15*b*b+b*g if j0==0 else Z)
    assert test(OCP.C8[2-j0],den).derivative(4)==zz
    assert not OCP.D[2-j0].derivative(4)
    assert OCP.C8[2-j0].degrees()[4]==1
print('Fixed-target support cones, competing columns and raw large-direction rows checked.')
def newnec(pp,bb):
    mat=getmat(bb)
    force=[insB(pp[idx],bb) for idx in lo]
    vecs=[det(replace(mat,ii,[-vv for vv in force])) for ii in range(5)]+[det(mat)]
    assert all(not ee or ii in (5,7) for vv in vecs+force for ii,ee in enumerate(vv.degrees()))
    den=120*vecs[0]*bb[0]+vecs[3]
    num=vecs[4]
    assert 6*d00[3]==4*f*g-(120*a*b+n)*(x*x+6*x+6)
    for row,rhs in zip(mat,force):
        assert dot(row,vecs[:5])+rhs*vecs[5]==0
    h3=4*vecs[1]*bb[1]-x*num-6*num-6*den+6*insB(pp[3],bb)*vecs[5]
    def homogenize(vv):
        d=int(vv.degrees()[4])
        coeffs=[vv.subs({4:0})]
        for ii in range(1,d+1):
            vv=vv.derivative(4)/ii
            coeffs.append(vv.subs({4:0}))
        return sum((vv*num**ii*den**(d-ii) for ii,vv in enumerate(coeffs)),Z)
    out=[homogenize(h3)]
    mm=full(pp,bb)
    for idx in (0,4):
        h=dot(mm[idx],vecs[:4]+vecs[5:])
        out.append(homogenize(h))
    assert all(not ee or ii in (5,7) for vv in out for ii,ee in enumerate(vv.degrees()))
    assert all(int(cc.q)%prime for vv in out for cc in vv.to_dict().values())
    return out


h3=3*t**3-6*t**2+9*t-4;C3=-t**2/2-t-5*O/6
def sub3(vv):
    return vv.compose(a,b,f,g,x,t,u,C3,s,r,y,w,n,m,p,q,j,i,k,l,*labels)%h3
def Bact(bb=b,gg=O):return [bb,gg,(12-3*t)*bb-gg]
def min43(bb):
    z=full(P,bb)
    z=[[sub3(p0) for p0 in row]for row in z]
    return {'m'+''.join(map(str,ix)):det([z[k] for k in ix])%h3 for ix in combinations(range(8),5)}

def forced():
    h3=3*t**3-6*t**2+9*t-4
    a0,b0,c0=newnec(P,R1)
    g0=J.resultant(a0,7).gcd(J.resultant(b0,7))
    assert g0 and g0.total_degree()==48 and not g0%(h3**16)
    assert not sub3(J) and not sub3(J.derivative(7))
    assert J.degrees()[7]==2 and J.derivative(7).derivative(7).gcd(h3)==1
    assert all(not sub3(z0) for z0 in R1+R2)
    mm=min43(Bact())
    tot=Z;degrees=[]
    for uu,vv in [('m01256','m01567'),('m01256','m03567'),('m01356','m01456')]:
        res=(mm[uu].resultant(mm[vv],4)%h3).resultant(h3,5)
        tot=tot.gcd(res);degrees.append(tot.degrees()[1])
    assert degrees==[99,24,0] and tot==1
    bb=Bact(O,Z)
    mat0=[[sub3(insB(p0.derivative(idx),bb)) for idx in [0,2,8,12]]+[sub3(insB(p1,bb))] for p0,p1 in zip(d00,P)]
    def mn(st,polar=False):
        rows=[[v0.derivative(6) if polar and k0 in (0,4) else v0 for v0 in mat0[k0]] for k0 in map(int,st)]
        return det(rows)%h3
    assert not mn('12356').derivative(6)
    assert (mn('12356').resultant(sub3(dot(M[0],bb)),4)%h3).resultant(h3,5).is_constant()
    assert (mn('12356').resultant(sub3(dot(M[0],bb)),4)%h3).resultant(h3,5)
    vv=[mn(st,True).resultant(h3,5) for st in ('01235','01245')]
    assert vv[0].gcd(vv[1])==1
    print('Forced rank: rational gcd H3^16, exceptional c double root, g!=0 cuts 99,24,0; g=0 finite and polar u excluded.')
forced()

def unforced():
    for ii in [0,3]:
        vv=P1[ii].subs({2:0,3:0})
        if ii==3:vv=vv.derivative(6)
        assert vv==-(120*a*b+n)*((x*x+6*x+6)/6 if ii==0 else x/2+O)
    assert P1[4].subs({0:0,2:0,3:0,12:0})==2*s*r
    assert P1[4].subs({1:0,2:0,3:0,12:0})==2*s*r
    assert (2*c+4).gcd(40*t-32)==1
    assert (3*t*t+6*t-7).gcd(40*t-32)==1
    OA.unit([P1[ii].subs({0:1,1:1,2:0,3:0,12:-120}) for ii in range(4,11)],'c t s r')
    if '--cross' in sys.argv:OCP.exceptional(*OCP.plane())
    print('Unforced rank: projective u=infinity checked separately.')
unforced()
def cpole():
    OC.slopes()
    hh=OC.rows11(P)
    OC.first(hh,'P')
    OC.eliminate(OC.simplify(OC.next_rows(hh)),'P')
cpole()

def apole():
    OA.structural()
    hh,t0=OA.limit(P)
    OA.constant_pole(hh,t0,'P')
    OA.low_rows(hh)
    h2=3*t*t+6*t-7
    assert all(not p0.subs({7:-2})%h2 for p0 in [M[1][1],M[1][2],M[2][2]])
    assert M[1][0].gcd(h2)==M[2][1].subs({7:-2}).gcd(h2)==1
    # b=g=0 implies r alone; an arbitrarily large pure member must obey the last row.
    OA.unforced(hh)
    ff=-5*b**2/2
    ll=[pp.compose(b*ff,b,ff,O,x,t,8*b,-3*t,s,(12-3*t)*b-O,y,w,-120*b*b*ff,O,p,q,j,i,k,l,*labels) for pp in hh]
    assert not any(ll[:4])
    ma=[[ll[ii].derivative(8),ll[ii].subs({8:0})]for ii in (4,5,7,8,10)]
    assert all(not row[0].derivative(8) for row in ma)
    OA.unit([ll[6],ll[9]]+[det(row) for row in combinations(ma,2)],'b t')
    print('Alpha pole: only P can be forced; both c+3t cases checked, no square-class assumption on t.')
apole()
