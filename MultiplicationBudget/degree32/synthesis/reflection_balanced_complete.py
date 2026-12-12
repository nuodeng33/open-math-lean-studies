"""Complete 31-adic boundary of the balanced monomial system. All shifts free.
The lower faces are always formed over QQ before reduction modulo 31.
"""
from reflection_free_rows import section,rows,fmpq_mpoly_ctx
from flint import nmod_mpoly_ctx
from itertools import product
from pathlib import Path
from hashlib import sha256
import tempfile,subprocess,argparse

ring=fmpq_mpoly_ctx.get(('a','b','d','f','g','x','t','u','c','s','r'))
a,b,d,f,g,x,t,u,c,s,r=ring.gens()
Z0=ring.constant(0)
O=ring.constant(1)
Y=[Z0]*32+[O]
_,_,eqs=rows(Y,a,b,d,f,g,x,t,u,c,s,r)
T,V,W,L0,quot,h=section(Y,a,b,d,f,g,x)
J=L0[3]-W[2]*g-W[1]*f
N=V[4]*quot[11]-quot[7]
assert h==40*a*b and quot[11]==x*h
assert (J+quot[11]/2).subs({0:1})==-20*b*(b**2+6*d-5)
assert N.subs({0:1,3:0,4:0})==4*b*(10*b*b*d-45*b*b+30*d*d-50*d-3)
names=ring.names()
R0=nmod_mpoly_ctx.get(names,31)

def mod(pp):
    return R0.from_dict({mm:int(cc.p)*pow(int(cc.q),-1,31)%31 for mm,cc in pp.to_dict().items()})

def low(pp,wt):
    cost=lambda mm:sum(i0*j0 for i0,j0 in zip(mm,wt))
    val=min(map(cost,pp.monoms()))
    return ring.from_dict({mm:cc for mm,cc in pp.to_dict().items() if cost(mm)==val})
pol=eqs
j1=[low(pp,(0,1,0,0,1,0,0,0,0,0,1)) for pp in eqs]
wt=(2,1,0,2,1,0,0,0,0,2,1)
j2=[low(pp,wt) for pp in eqs]
j3=[low(pp,wt) for pp in j1]

def emit(polys,sub,guard=None,slotnames=names):
    fields=[v for idx,v in enumerate(slotnames) if idx not in sub]
    lines=[str(q).replace(' ','') for pp in polys if (q:=pp.subs(sub))]
    if guard:
        fields.append('j')
        lines.append('j*'+guard+'-1')
    return (','.join(fields)+'\n31\n'+',\n'.join(lines)+'\n').encode()

def chart(prefix,ps,sub,indices):
    if not indices:
        yield prefix,ps,sub
        return
    L,*others=indices
    for i,j in enumerate(L):
        ss={**sub,**{idx:0 for idx in L[:i]},j:1}
        yield from chart(prefix+names[j],ps,ss,others)

def systems():
    for tag,ps,sub,idx in [('m',pol,{},[(0,1,4,10)]),('n',j1,{},[(0,3,9),(1,4,10)]),('p',j2,{},[(2,5,6),(1,4,10)]),('q',j3,{},[(2,5,6),(0,3,9),(1,4,10)])]:
        for name,PP,ss in chart(tag,ps,sub,idx):
            for iu,ic in product((0,1),repeat=2):
                if tag=='m' and name=='ma':continue
                ll=list(PP)
                cut=dict(ss)
                if iu:
                    ll[1:4]=[pp.derivative(7) for pp in ll[1:4]]
                    cut[7]=0
                if ic:
                    ll[4:]=[pp.derivative(8) for pp in ll[4:]]
                    cut[8]=0
                ll=list(map(mod,ll))
                if any(pp.subs(cut).is_constant() and pp.subs(cut) for pp in ll):continue
                yield name+str(iu)+str(ic),ll,cut
# p or q charts resquare B via H= b^2 / a. d=1,b=1,PDB01 a may vanish.
Z=Z0
par=(1,0,1,1,1,0,1,1,0,1,1)
degree=(5,7,6,7,9,11,10,11,13,12,13)

def lift(pp,idx,q=True):
    dic={}
    for m0,cc in pp.to_dict().items():
        aa,bb,dd,ff,gg,xx,tt,uu,cc0,ss,rr=m0
        hh=(bb+gg+rr-par[idx])//2
        zz=(hh+aa+ff+ss-degree[idx]%2)//2
        assert zz>=0 and (bb+gg+rr)%2==par[idx] and (hh+aa+ff+ss-degree[idx])%2==0
        if not q and zz:continue
        out=(zz if q else aa,hh if q else 0,dd,ff,gg,xx,tt,uu,cc0,ss,rr)
        assert out not in dic
        dic[out]=cc
    return ring.from_dict(dic)
L=[lift(pp,ii) for ii,pp in enumerate(eqs)]
Pdb=[lift(pp,ii,False) for ii,pp in enumerate(eqs)]

def tri(LL,ty):
    ps=LL[:]
    ps[6]+=2*(a if ty=='q' else Z)*ps[4]
    ps[7]+=2*(O if ty=='q' else a)*ps[6]+2*ps[5]-(3*(a if ty=='q' else Z)-2*d)*ps[4]
    return ps
pt=tri(L,'q')
pd=tri(Pdb,'p')

def ext(ps):
    p=ps[:]
    zcut={5:0,7:0,8:0,9:0,10:0}
    def l(pp):return pp.subs(zcut)
    def twice(pp):return l(pp)+2*t*l(pp.derivative(7))
    out=[l(pp.derivative(8)) for pp in p[8:]]+[l(p[0])]
    out +=[l(p[4])+x*l(p[4].derivative(8).derivative(5)),l(p[7])+x*l((p[7].derivative(8)+p[0]).derivative(5))]
    assert not l(p[7].derivative(8)+p[0])
    for ii in range(3):
        z=p[8+ii].derivative(8)+p[1+ii]
        assert not twice(z)
        out.append(l(p[8+ii])+x*twice(z.derivative(5))+u*l(z.derivative(7))-(l(p[5])*l(z.derivative(9))+l(p[6])*l(z.derivative(10)))/2)
    return out

def tcorner():
    ps=[p0.subs({6:1}) for p0 in pt]
    def change(pp):
        val=c*pp.subs({8:0})+pp.derivative(8)
        return val.compose(a,b,d,f,g,c*x,t,u,c,s,r)
    ps[7]+=c*ps[0]
    ps[10]-=3*ps[8]+3*ps[9]
    eq=[change(pp) for pp in ps]
    for ii in (0,1,2,3,4,7):
        assert not eq[ii]%c
        eq[ii]=eq[ii]//c
    eq[10]-=2*eq[7]
    eq.append(eq[1]*g-eq[2]*f)
    wt=(1,1,1,3,3,2,0,0,3,6,6)
    return [low(eq[ii],wt) for ii in (0,4,5,6,7,8,9,10,11)]

# For a=1, H=b^2, v=g/b and R=r/b. The reordering is the one
# used for the larger modular computation.

def main_input():
    L1=list(pt)
    L1[7]+=c*L1[0]
    L1[10]-=3*L1[9]+3*L1[8]
    inputs=emit(list(map(mod,L1)),{0:1}).splitlines()
    inputs[0]=b'd,x,f,h,v,u,t,s,r,c'
    return b'\n'.join([inputs[0]]+[line.replace(b'b',b'h').replace(b'g',b'v') for line in inputs[1:]])+b'\n'



def auxiliary():
    # a=1, b unit, u pole. b is H and g is g/b in the divided system.
    for ic in (0,1):
        ll=list(pt)
        ll[1:4]=[pp.derivative(7) for pp in ll[1:4]]
        if ic:
            ll[4:]=[pp.derivative(8) for pp in ll[4:]]
        yield 'ab1'+str(ic),emit(list(map(mod,ll)),{0:1,7:0,**({8:0} if ic else {})})
    # a=1, b small and g or r unit.
    for iu,ic in product([0,1],repeat=2):
        ll=list(eqs)
        if iu:
            ll[1:4]=[pp.derivative(7) for pp in ll[1:4]]
        if ic:
            ll[4:]=[pp.derivative(8) for pp in ll[4:]]
        sub={0:1,1:0,**({7:0} if iu else {}),**({8:0} if ic else {})}
        for key in ['g','r']:
            if key=='g' and ic and not iu:
                yield 'au01x',emit(list(map(mod,ll)),sub,'g*x')
                continue
            yield 'au'+str(iu)+str(ic)+key,emit(list(map(mod,ll)),sub,key)
    # a=1, b and c nonzero, c pole. Also covers nab01, by setting H=0.
    yield 'bsc',emit(list(map(mod,ext(pt))),{0:1,8:0,9:0,10:0})
    # b^2 has the scale of a,f,s
    yield 'bsdp',emit(list(map(mod,ext(pd))),{2:1,1:0,8:0,9:0,10:0})



def boundary():
    exceptional={'qtab01':'fgsr','qtab11':'fgsr','qxab00':'tc','qxar10':'ftcs','qxsb10':'gtcr'}
    for tag,ll,ss in systems():
        if tag in ('nab01','pdb01'):
            continue
        if tag=='mb01':
            ll[4]=mod(eqs[4].subs({8:0}))
        if tag in exceptional:
            for key in exceptional[tag]:
                assert names.index(key) not in ss
                yield tag+'_'+key,emit(ll,ss,key)
        else:
            yield tag,emit(ll,ss)
    yield from auxiliary()
    for nm,weights,cut,free in [
        ('bxs',(4,1,1,0,0,0,2,0,3,0,1),{3:14,4:11,9:5},(0,1,2,6,8,10)),
        ('bxr',(3,4,1,0,0,0,2,0,3,2,0),{3:11,4:14,10:5},(0,1,2,6,8,9))]:
        pp=[mod(low(p0.subs({5:1}),weights)) for p0 in pt[4:]]
        for tag,ll,ss in chart(nm,pp,{**cut,5:0,7:0},[free]):
            if not any(p0.subs(ss).is_constant() and p0.subs(ss) for p0 in ll):
                yield tag,emit(ll,ss)



# A=a/s, F=f/s, B=b^2/s, G=g/b, r=r/b, new s=old s^2

def liftS(pp,idx):
    out={}
    for m0,cc in pp.to_dict().items():
        aa,bb,dd,ff,gg,xx,tt,uu,cc0,ss,rr=m0
        hh=(bb+gg+rr-par[idx])//2
        zz=(hh+aa+ff+ss-degree[idx]%2)//2
        assert zz>=0
        key=(aa,hh,dd,ff,gg,xx,tt,uu,cc0,zz,rr)
        assert key not in out
        out[key]=cc
    return ring.from_dict(out).subs({5:1})
P=[liftS(pp,jj) for jj,pp in enumerate(eqs)]



def edges():
    # qxsb. a,b,g,f,s denote a/s, b^2/s, g/b, f/s, s^2.
    assert P[0]==12*a**5*s**2+200*a**3*d*s+100*a**3*s+180*a**2*b*s-120*a*d*d-120*a*d-20*a-40*b*d-20*b+2*f*g/3
    assert P[3].derivative(7)==100*a**3*s-120*a*d+3*a*g-60*a-20*b+3*f
    def top(vv):
        weights=(1,1,vv,1,1,0,2*vv,0,3*vv,4*vv+1,vv+1)
        target=(vv+1,3*vv,4*vv+1,2*vv+1,4*vv,4*vv+2,3*vv+1)
        for pp,pw in zip(P[4:],target):
            face=low(pp,weights)
            assert all(sum(i*j for i,j in zip(m,weights))==pw for m in face.monoms())
            yield mod(face)
    faces=[list(top(vi)) for vi in [1,2,3]]
    aa,bb,dd,ff,gg,xx,tt,uu,cc,ss,rr=R0.gens()
    assert faces[1][0]==2*rr
    assert faces[1][1]==4*dd**3+2*cc
    assert faces[1][3]==29*dd**2*gg+27*dd*rr+29*gg*tt
    assert faces[1][6].subs({10:0})==15*dd**3*gg+25*dd*gg*tt+9*cc*gg
    assert faces[1][5]==30*gg*ss
    cut={0:0,1:0,3:0,5:0,7:0}
    assert all(not p0.derivative(jj) for jj in [0,1,3] for p0 in faces[0])
    for tag,ll,sub in chart('es',faces[0],cut,[(2,6,8,9,10)]):
        if not any(pp.subs(sub).is_constant() and pp.subs(sub) for pp in ll):
            yield tag,emit(ll,sub)
    # Endpoint g=1, b=-1/40, f=1/8, a=1/40.
    yield 'end3',emit(faces[2],{0:7,1:-7,3:4,4:1,5:0,7:0})



def identity_checks():
    for pp,eps,dd in zip(eqs,par,degree):
        assert pp.degrees()[7]<=1 and pp.degrees()[8]<=1
        assert all(int(co.q)%31 for co in pp.coeffs())
        assert all(2*dd+3*eps==sum(ii*jj for ii,jj in zip(mm,(2,3,4,6,7,4,8,8,12,10,11))) for mm in pp.monoms())
        mn=min(sum(ii*jj for ii,jj in zip(mm,wt)) for mm in pp.monoms())
        assert mn==eps+2*(dd%2)
    # ma01, g a unit, b reduces to zero
    sub={0:1,1:0,3:0,5:0,9:0,10:0}
    z6,z5,z3=[pp.derivative(8).subs(sub) for pp in eqs[8:]]
    assert z6==(120*d**3-300*d**2-36*d-g**2+10)/3
    assert z3-3*z5==4*g*(30*d**2-50*d-3)/3
    assert eqs[4].subs(sub)==g*z6/3+2*g**3/27
    mix=eqs[10].derivative(8)+eqs[3]-3*(eqs[9].derivative(8)+eqs[2])
    assert mix.derivative(5).subs(sub)==(-40*d+100*O/3)*g
    assert mod((30*d**2-50*d-3)).gcd(mod(-40*d+100*O/3))==1
    for ii in range(3):
        q=eqs[ii+8].derivative(8)+eqs[ii+1]
        q=q.subs({5:0,9:0,10:0})
        assert q.subs({7:0})+2*t*q.derivative(7)==0
    for pp in (pd,pt):
        assert pp[5].derivative(8)==2*s and pp[6].derivative(8)==2*r
        assert not (pp[7].derivative(8)+pp[0])%x
    assert pt[4].derivative(8)==-40*x
    assert (pt[7].derivative(8)+pt[0])//x==100*a-20*b-120*d-20*x
    assert (pd[7].derivative(8)+pd[0])//x==-20-120*a*d-20*a*x
    assert pd[9].derivative(8).subs({2:1,5:0,9:0,10:0})==40-2*g-2*g*t
    assert all(mod(pt[1]).subs({0:1,2:k0,1:5-6*k0,3:0,4:0,5:0,9:0}) for k0 in [4,5])
    # Verify both t endpoint reductions
    aa,bb,dd,ff,gg,xx,tt,uu,cc,ss,rr=R0.gens()
    tt0=list(map(mod,tcorner()))
    assert tt0[0]==12*aa**2+25*aa*bb+14*aa*dd+22*bb*dd+4*dd**2
    assert tt0[4]==24*aa+20*bb+27*dd
    for av,dv,k1,k2,k3,k4,k5 in [(0,0,0,0,0,0,0),(1,5,12,1,22,1,19),(1,4,16,17,3,17,15)]:
        top0=[p0.subs({0:av,2:dv,1:5*av-6*dv}) for p0 in tt0]
        assert top0[1]==22*xx
        assert [q0.subs({5:0}) for q0 in top0[5:]]==[
            29*ff+23*cc+k1,29*gg+23*cc+k2,16*ff+16*gg+9*cc+k3,k4*ff+k5*gg]
    assert [q0.subs({0:0,1:0,2:0,8:0}) for q0 in tt0[2:4]]==[2*ss,2*rr]
    print('Weighted orders, slope cancellations and the two exceptional directions checked.')




def further_checks():
    # After division by the odd scale all rows have the claimed minimal order.
    for i0,pp in enumerate(eqs):
        assert all(mm[1]+mm[4]+mm[10]==par[i0] for mm in j1[i0].monoms())
        assert all(sum(ii*jj for ii,jj in zip(mm,wt))==par[i0]+2*(degree[i0]%2)
                   for jj0 in (j2,j3) for mm in jj0[i0].monoms())
    # qxab first-order congruences are identical to the earlier x corner.
    aa,bb,dd,ff,gg,xx,tt,uu,cc,ss,rr=R0.gens()
    cut={0:1,1:1,2:0,5:1,6:0,8:0}
    assert [mod(pp).subs(cut) for pp in j3[:5]]==[
        11*ff*gg+11, ff*uu+12*ff-ss-8, uu*gg+12*gg-rr-8,
        3*ff*uu+22*ff*gg+2*ff+3*uu*gg+2*uu+5*ss+2*gg+5*rr+9,2*ss*rr]
    assert eqs[3].derivative(7)==100*a**3*b-120*a*b*d-60*a*b*x-20*b**3+3*f*b+3*a*g
    # a=0,b=1,c pole. The coefficient of c in row 4 vanishes in the limit,
    # because cx is bounded. Check the limiting coefficient in row 7.
    assert (J+quot[11]/2).subs({0:0,1:1})==-20
    assert eqs[4].derivative(8)==-40*a*b*x
    assert eqs[1].derivative(7)==f and eqs[2].derivative(7)==g
    assert pow(6,15,31)==30



def generate():
    identity_checks()
    further_checks()
    jobs=[*boundary(),*edges(),('main',main_input())]
    assert len(jobs)==len(dict(jobs))==101
    digest=sha256()
    for name,data in sorted(jobs):
        digest.update(name.encode()+b'\0'+data)
    assert digest.hexdigest()=='9e5850a21ac504c6687c3d1d97f66ce14c8d27a7bc761c4b71ad216b3e453e81'
    print('Balanced main system and 100 boundary systems. SHA256:',digest.hexdigest())
    return jobs



def run_solver(directory,name,mode,exe):
    src=directory/(name+'.in')
    dst=directory/(name+'.'+str(mode)+'.out')
    big=name=='main'
    flags=['-t','4' if big else '1','-l',str(mode),'-s','16' if big else '15',
           '-g','1','-v','0']
    subprocess.run([exe,*flags,'-f',str(src),'-o',str(dst)],check=True,timeout=590 if big else 45)
    assert dst.read_text().splitlines()[-1]=='[1]:',name


if __name__=='__main__':
    cli=argparse.ArgumentParser()
    cli.add_argument('--emit',type=Path)
    cli.add_argument('--msolve')
    args=cli.parse_args()
    jobs=generate()
    if args.emit or args.msolve:
        with tempfile.TemporaryDirectory() as tmp:
            folder=args.emit or Path(tmp)
            folder.mkdir(exist_ok=True,parents=True)
            for name,data in jobs:
                (folder/(name+'.in')).write_bytes(data)
                if args.msolve:
                    for mode in (1,2):
                        run_solver(folder,name,mode,args.msolve)
            if args.msolve:
                print('Both exact modes passed for all 101 inputs.')
