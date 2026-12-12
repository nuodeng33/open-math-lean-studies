"""Finite tenth chart. Rational change of odd column and 31-adic boundary inputs."""
from itertools import product,combinations_with_replacement
from pathlib import Path
from hashlib import sha256
import argparse
import subprocess
import tempfile
from flint import fmpq_mpoly_ctx,nmod_mpoly_ctx
from reflection_tenth_signs import E

names=('a','d','f','x','t','u','c','s','w','b','g','r')
Q=fmpq_mpoly_ctx.get(names)
k=nmod_mpoly_ctx.get(names,31)
A,D,F,X,T,U,C,S,W,B,G,R=Q.gens()
one=Q.constant(1)
zero=Q.constant(0)
wt=(1,2,3,2,4,4,6,5,0,0,2,4)
deg=(5,7,6,7,9,11,10,11,13,12,13)
odd=(0,2,7)


def change(p0,kk):
    out={}
    for mm,co in p0.to_dict().items():
        w,b,d,f,g,x,t,u,c,s,r=mm
        m=(0,d,f,x,t,u,c,s,w,b,g,r)
        ee=kk-sum(ii*jj for ii,jj in zip(m,wt,strict=True))
        assert ee>=0 and int(co.q)%31!=0
        out[(ee,)+m[1:]]=co
    return Q.from_dict(out)


orig=[change(z,kk) for z,kk in zip(E,deg,strict=True)]
polys=[pp.compose(A,D,F,X,T,U,C,S,W,B+3*W/8,G,R) for pp in orig]
for i,j,mult in [(3,1,1),(7,5,2),(10,8,1)]:
    polys[i]-=mult*W*polys[j]/8


def transform(pp,jj):
    # Assign a,f,s odd order 1 and w order -2. Only even powers remain.
    out={}
    for mm,val in pp.to_dict().items():
        power=sum(mm[ii] for ii in odd)-2*mm[8]-jj%2
        assert power>=0 and power%2==0
        assert int(val.q)%31
        key=(power//2,)+mm
        out[key]=val
    return out


expansions=[transform(pp,jj) for pp,jj in zip(polys,deg,strict=True)]
jets=[Q.from_dict({ii[1:]:v for ii,v in data.items() if not ii[0]}) for data in expansions]
# When a is the chosen odd pivot, use A for the square of its old value.
lift=[Q.from_dict({(ii[0],)+ii[2:]:v for ii,v in data.items()}) for data in expansions]
assert all(len(pp)==len(data) for pp,data in zip(lift,expansions))
assert all(pp.subs({0:0})==jj.subs({0:1}) for pp,jj in zip(lift,jets))
assert all(pp.degrees()[5]<=1 and pp.degrees()[6]<=1 for pp in polys)


def mod(pp):
    return k.from_dict({mm:int(v.p)*pow(int(v.q),-1,31)%31 for mm,v in pp.to_dict().items()})


def low(pp,weights):
    def cost(mm):
        return sum(ii*jj for ii,jj in zip(mm,weights,strict=True))
    lo=min(map(cost,pp.monoms()))
    return Q.from_dict({mm:cc for mm,cc in pp.to_dict().items() if cost(mm)==lo})


def polar_rows(ps,scaled):
    # replace R9,R7 by triangular combinations before extracting slopes
    p=ps[:]
    if scaled:
        p[6]+=2*A*p[4]
        p[7]+=2*p[6]+2*B*p[5]-(3*A-2*D)*p[4]
    else:
        p[6]+=2*A*p[4]
        p[7]+=2*A*p[6]+2*B*p[5]-(3*A**2-2*D)*p[4]
    return p


def refined_c(ps,scaled):
    p=polar_rows(ps,scaled)
    zcut={3:0,5:0,6:0,7:0,11:0}
    def l(pp):
        return pp.subs(zcut)
    def twice(pp):
        return l(pp)+2*T*l(pp.derivative(5))
    out=[l(pp.derivative(6)) for pp in p[8:]]+[l(p[0])]
    out+=[l(p[4])+X*l(p[4].derivative(6).derivative(3)),
          l(p[7])+X*l((p[7].derivative(6)+p[0]).derivative(3))]
    assert not l(p[7].derivative(6)+p[0])
    assert p[4].derivative(6)==-40*X*B*(one if scaled else A)
    assert p[5].derivative(6)==2*S and p[6].derivative(6)==2*R
    assert p[7].derivative(6)+p[0]==X*((5*W/2-120*D*B+100*A*B-20*X*B)
                                      if scaled else (5*A**3*W/2-120*A*D*B+100*A**3*B-20*A*X*B))
    for ii in range(3):
        z=p[8+ii].derivative(6)+p[1+ii]
        assert not twice(z)
        out.append(l(p[8+ii])+X*twice(z.derivative(3))+U*l(z.derivative(5))
                   -(l(p[5])*l(z.derivative(7))+l(p[6])*l(z.derivative(11)))/2)
    return out


def emit(pol,sub,guard=None):
    fields=[v for idx,v in enumerate(names) if idx not in sub]
    lines=[str(qq).replace(' ','') for pp in pol if (qq:=mod(pp).subs(sub))]
    if guard is not None:
        fields.append('j')
        key,_,val=guard.partition('+')
        lines.append('j*'+key+('+'+val+'*j' if val else '')+'-1')
    return (','.join(fields)+'\n31\n'+',\n'.join(lines)+'\n').encode()


def charts(tag,pol,sub,main=(8,9,10,11)):
    for j0,j1 in enumerate(main):
        ss=dict(sub)
        ss.update({idx:0 for idx in main[:j0]})
        ss[j1]=1
        if any(qq.is_constant() and qq for pp in pol if (qq:=mod(pp).subs(ss))):
            continue
        yield tag+names[j1],pol,ss


def systems():
    for i0,j0 in enumerate(odd):
        ss={kk:0 for kk in odd[:i0]}
        ss[j0]=1
        for ji in (None,1,3,4):
            sub=ss if ji is None else {**ss,ji:1}
            L=polys if ji is None else jets
            for ui,ci in product((0,1),repeat=2):
                if not (i0 or ji or ui or ci):
                    continue
                p0=list(L)
                if ui:
                    p0[1:4]=[pp.derivative(5) for pp in p0[1:4]]
                if ci:
                    p0[4:]=[pp.derivative(6) for pp in p0[4:]]
                sub2=dict(sub)
                if ui:
                    sub2[5]=0
                if ci:
                    sub2[6]=0
                tag='te'+str(i0)+str(ji or 0)+str(ui)+str(ci)
                yield from charts(tag,p0,sub2)


def refined():
    for j0 in (None,1,4):
        ps=refined_c(lift if j0 else polys,bool(j0))
        sub={0:int(not j0),6:0,7:0,11:0}
        if j0:
            sub[j0]=1
        yield from charts('ccz'+str(j0 or 0),ps,sub,(8,9,10))


def projective(tag,ps,pivots,sub={}):
    """At least one of the weighted coordinates has nonzero residue."""
    for name,pol,ss in charts(tag,ps,sub,pivots):
        yield name,emit(pol,ss)


def outer():
    # Index 0/1/2: first odd pivot a/f/s. Index 0/1/3/4: direct, d, x, t.
    # Last two digits: u and c poles. Last letter: projective direction.
    # Exception values are in the shifted b-coordinate. For x=a'=b=1
    # the value of f will be determined in the residue field later.
    exceptional={
        'te0401b':{'d':0,'f':0,'x':0,'g':0,'s':0,'r':0},
        'te0411b':{'d':0,'f':0,'x':0,'g':0,'s':0,'r':0},
        'te1000w':{'d':0,'x':0,'t':0,'u':0,'s':0,'b':7,'g':0,'r':0},
        'te1001w':{'d':0,'x':0,'t':0,'u':0,'s':0,'b':7,'g':0,'r':0},
        'te2000w':{'d':0,'x':0,'t':0,'c':0,'b':9,'g':0,'r':0},
        'te2010w':{'d':0,'t':0,'c':0,'b':9,'g':0,'r':0},
        'te0300b':{'d':0,'t':0,'c':0},
        'te0310r':{'d':0,'t':0,'c':0,'f':0,'s':0},
        'te2310b':{'d':0,'t':0,'c':0,'r':0,'g':0}
    }
    # For these cases either w or b is nonzero and we use the expanded c rows.
    exceptions_c={'te0001w','te0001b','te0101w','te0401w'}
    seen=set()
    for tag,pp,ss in systems():
        if tag in exceptions_c:
            seen.add(tag)
            continue
        if tag not in exceptional:
            yield tag,emit(pp,ss)
        else:
            seen.add(tag)
            for key,val in exceptional[tag].items():
                assert names.index(key) not in ss
                # Convert to a polynomial with only positive exponents.
                yield tag+'_'+key,emit(pp,ss,key if not val else key+'+'+str(31-val))
    assert seen==set(exceptional)|exceptions_c
    for name,pp,ss in refined():
        if name in ('ccz0w','ccz0b','ccz1w','ccz4w'):
            yield name,emit(pp,ss)



pf=[pp.compose(A,D,F*0+1,X,T,U,C,S,W*0+1,B+one/40,G,R) for pp in polar_rows(polys,False)]
wf=(2,1,0,1,2,2,0,1,0,3,4,2)

def decompose(p0):
    return p0.subs({6:0}),p0.derivative(6)
def comp():
    RA=pf[10]-pf[3].derivative(5)*pf[8]
    RA-=RA.derivative(6).derivative(7)*pf[5]/2+RA.derivative(6).derivative(11)*pf[6]/2
    SA=pf[3]-pf[3].derivative(5)*pf[1]
    A3,B3=decompose(RA)
    A11,B11=decompose(pf[4])
    assert not (B3+SA)%X and not B11%X
    B3=(B3+SA)//X
    B11=B11//X
    return [A3*B11-A11*B3]
def levels():
    out0=[low(pp,wf) for pp in pf]
    out1=[pp.derivative(6) if ii>=4 else pp for ii,pp in enumerate(out0)]+[low(comp()[0],wf)]
    return out0,out1
def fcharts():
    for pp,weight in zip(pf,(4,2,3,2,3,1,2,4,2,3,2)):
        assert all(sum(i*j for i,j in zip(mm,wf))==weight for mm in low(pp,wf).monoms())
    for jj,ps in enumerate(levels()):
        yield from projective('f'+str(jj),ps,(0,1,3,4,5,7,9,10,11),{2:0,8:0,**({6:0} if jj else {})})




pt=polar_rows(lift,True)
def tcorner():
    pol=[pp.subs({9:1,4:1}) for pp in pt]
    def ic(pp):
        # c -> 1/C, x -> CX
        v1=pp.subs({6:0})*C+pp.derivative(6)
        return v1.compose(A,D,F,X*C,T,U,C,S,W,B,G,R)
    P=[ic(pol[ii]) for ii in range(4,11)]
    assert not P[0]%C and not (P[3]+pol[0].compose(A,D,F,X*C,T,U,C,S,W,B,G,R))%C
    P[0]=P[0]//C
    P[3]=(P[3]+pol[0].compose(A,D,F,X*C,T,U,C,S,W,B,G,R))//C
    P[-1]-=2*P[3]
    return [pol[0].compose(A,D,F,X*C,T,U,C,S,W,B,G,R)]+P

wtT=(1,1,3,2,0,0,3,6,1,0,3,6)
ps=[pp.compose(A,D,F,X,T,U,C+3*A/2,one,one,B-one/24,G,R) for pp in polar_rows(polys,False)]
wt1=(2,4,6,4,3,0,12,0,0,10,9,8)
wt2=(7,4,6,4,3,0,12,0,0,10,9,8)
wt3=(7,4,6,9,3,3,12,0,0,10,9,8)

# R unit x=1, A = old a^2, B=origin.
wr=(1,1,1,0,2,0,3,2,1,1,1,0)
wrs=[p.subs({3:1,11:1}) for p in pt[4:]]
def second(p0,dd):
    out={}
    for mm,co in p0.to_dict().items():
        key=mm[:2]+(sum(ii*jj for ii,jj in zip(wr,mm))-dd,)+mm[3:]
        assert min(key)>=0
        assert key not in out
        out[key]=co
    return Q.from_dict(out)


def rcase():
    return [second(pp,ii) for pp,ii in zip(wrs,[2,5,3,3,6,4,4])]


wr2=(6,2,1,0,4,0,6,2,0,0,0,0)
pB=[pp.subs({3:1,9:1}) for pp in pt[4:]]
wB1=(3,1,0,0,2,0,3,1,1,0,0,0)
wB2=(4,1,0,0,2,0,3,0,4,0,0,2)

def orders(pp,weights):
    return min(sum(i*j for i,j in zip(mm,weights,strict=True)) for mm in pp.monoms())


def check_corners():
    a,d,f,x,t,u,c,s,w,b,g,r=k.gens()
    assert all(pow(val,15,31)==30 for val in [3,6,-231])
    assert [mod(pp.subs({0:0,1:0,4:0,6:0,8:0,9:1,3:1})) for pp in pt[:5]]==[
        11*f*g+11, f*u+12*f-s-8, u*g+12*g-r-8,
        3*f*u+22*f*g+2*f+3*u*g+2*u+5*s+2*g+5*r+9,2*s*r]
    # t unit, c polar. Here c means the inverse and x is the old x*c.
    lt=[mod(low(pp,wtT)) for pp in tcorner()]
    assert lt[0]==12*a*a+14*a*d+15*a*w+4*d*d+5*d*w
    assert lt[4]==24*a+27*d+13*w
    assert [lt[ii].subs({0:0,1:0,8:0}) for ii in (1,5,6,7)]==[
        22*x,29*f+23*c,23*c+29*g,10*f+23*c+10*g]
    assert [lt[ii].subs({0:0,1:0,8:0,6:0}) for ii in (2,3)]==[2*s,2*r]
    # s=1. Using 1/8 as a rational number here is essential.
    mix=ps[10]+ps[8]/8
    assert [orders(pp,wt1) for pp in ps]==[10,4,9,4,8,12,10,12,6,9,6]
    assert orders(ps[2].subs({5:0}),wt1)==12 and ps[2].derivative(5)==G
    L1=[mod(low(pp,wt1)) for pp in ps+[mix]]
    assert L1[0]==30*a**5+7*a**3*d+19*a**3*x+5*a*d**2+5*a*d*x+6*a*x**2
    assert L1[4]==13*a**2*x+2*r and L1[5].derivative(6)==2
    assert L1[6].derivative(9)==28 and not L1[5].subs({0:0,1:0,2:0,3:0,4:0,6:0})
    assert not L1[6].subs({0:0,1:0,2:0,3:0,4:0,6:0,9:0,11:0})
    assert not (ps[0]-2*F*G/3)%A
    assert mod(((ps[0]-2*F*G/3)//A).subs({0:0,1:0,9:0}))==6*x**2
    assert mod(ps[3].subs({0:0,1:0,2:0,4:0,5:0,6:0,9:0,10:0,11:0}))==14*x
    assert L1[8]==-f-3*t**2 and L1[11]==12*a**3+26*a*d+13*a*x
    assert L1[9]==2*L1[11]*t+11*f*t+21*t**3-g
    assert L1[7].subs({0:1,2:0,4:0,10:0})==2+24*d+23*d*d+19*d**3
    assert mod(low(ps[1].subs({5:0}),wt1))==-x
    assert mod(low(ps[3].subs({5:0}),wt1))==14*x
    assert ps[3].derivative(5)==100*A**3*B-5*A**3/3-120*A*D*B+5*A*D-60*A*X*B+5*A*X/2+3*A*G+3*F*B-F/8
    assert mod(low(ps[7],wt3))==19*d**3+7*f**2+21*f*t**2-2*t*g
    assert mod(low(mix,wt3))==26*a*d+26*d**2*t-4*t*r
    assert mod(low(ps[0],wt3))==5*a*d*d+11*f*g
    assert orders(ps[1]+X-F*U,wt1)>9
    print('T and S corners: rational orders and mod 31 obstructions checked.')

def xcharts():
    lead=[low(pp,wr) for pp in wrs]
    assert all(not set(ii for ii,vv in enumerate(pp.degrees()) if vv>0)-{0,1,2,4,6,7} for pp in lead)
    for idx in (0,1,4,6,7):
        yield 'r0'+names[idx],emit(lead,{3:0,8:0,9:0,10:0,11:0,idx:1})
    small=[low(pp,wr2) for pp in rcase()]
    simple=[pp.subs({2:1}) for pp in small]
    for pp,pp0 in zip(small,simple):
        assert pp==pp0.compose(A,D,F,X,T,U,C,S,W*F**2,B,G,R)
        assert all(i0 in (0,1,4,6,7,8) or vv<=0 for i0,vv in enumerate(pp0.degrees()))
    # Check shared chart without negative powers: f=11,r=5 are units.
    for pp,jj in zip(pB,simple):
        left=mod(low(pp,wB1)).subs({2:11,10:14,11:5})
        right=mod(jj.compose(121*A,D,F,X,T,U,C,S/11,121*W/5,B,G,R))
        assert left and left*right.leading_coefficient()==right*left.leading_coefficient()
    yield from projective('r1',simple,(0,1,4,6,7,8),{2:0,3:0,5:0,9:0,10:0,11:0})
    sb=[low(pp,wB2).subs({2:14,10:11,7:5}) for pp in pB]
    yield from projective('s1',sb,(0,1,4,6,8,11),{2:0,3:0,5:0,7:0,9:0,10:0})


def affine():
    # In every degree-1 relation generated here the added quadratic
    # monomials are irrelevant. The computation need not give the unit ideal.
    sq=polys+[v1*v2 for v1,v2 in combinations_with_replacement([W,B,G,R],2)]
    lines=emit(sq,{0:1}).splitlines()
    lines[0]=b'd,x,f,u,t,s,c,r,g,w,b'
    return b'\n'.join(lines)+b'\n'


def run_solver(directory,name,mode,exe):
    src=directory/(name+'.in')
    dst=directory/(name+'.'+str(mode)+'.out')
    big=name=='affine'
    flags=['-t','3' if big else '1','-l',str(mode),'-s','16' if big else '15',
           '-g','1','-v','0']
    subprocess.run([exe,*flags,'-f',str(src),'-o',str(dst)],check=True,timeout=300 if big else 45)
    out=dst.read_text().splitlines()
    if big:
        data=''.join(line for line in out if not line.startswith('#'))
        assert data.startswith('[') and data.endswith(']:')
        assert {'b^1','w^1','g^1','r^1'}<=set(data[1:-2].split(','))
    else:
        assert out[-1]=='[1]:',name


def generate():
    check_corners()
    jobs=[*outer(),*fcharts(),*xcharts(),('affine',affine())]
    assert len(jobs)==len(dict(jobs))==142
    dig=sha256()
    for name,data in sorted(jobs):
        dig.update(name.encode()+b'\0'+data)
    assert dig.hexdigest()=='c34265494a198cb882ff3bf7127fb78aee3d2504a04f905f8c6fa6376cd1db6f'
    print('One square-zero module and 141 boundary inputs. SHA256:',dig.hexdigest())
    return jobs


if __name__=='__main__':
    cli=argparse.ArgumentParser()
    cli.add_argument('--emit',type=Path)
    cli.add_argument('--msolve')
    args=cli.parse_args()
    tasks=generate()
    if args.emit or args.msolve:
        with tempfile.TemporaryDirectory() as tmp:
            folder=args.emit or Path(tmp)
            folder.mkdir(exist_ok=True,parents=True)
            for name,data in tasks:
                (folder/(name+'.in')).write_bytes(data)
                if args.msolve:
                    for mode in (1,2):
                        run_solver(folder,name,mode,args.msolve)
            if args.msolve:
                print('Both exact modes passed for all 142 inputs.')
