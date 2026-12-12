"""D10 unit, D9 zero, G unit. Full-shift leading forms and F31 charts."""
from reflection_free_rows import section,rows,fmpq_mpoly_ctx
from flint import nmod_mpoly_ctx
from pathlib import Path
from hashlib import sha256
import argparse,subprocess,tempfile

# H=G^2, R=r/G. The equations have F=0 and arbitrary low shifts.
ctx=fmpq_mpoly_ctx.get(('a','d','x','s','t','u','c','g','r'))
a,d,x,s,t,u,c,g,r=ctx.gens()
Z,O=ctx.constant(0),ctx.constant(1)
Y=[Z]*32+[O]
T,V,W,L,P,h=section(Y,a,Z,d,u,g,x)
assert h==P[11]==L[3]-W[2]*g==0
assert P[7]==2*u*g/3
_,_,E=rows(Y,a,Z,d,Z,g,x,t,u,c,s,g*r)
assert E[2].derivative(5)==g
assert E[3].derivative(5)==W[2]*g
E[3]-=3*a*E[2]
assert not E[3].derivative(5)
names=('a','d','x','r','s','t','c','h')
Q=fmpq_mpoly_ctx.get(names)
F=nmod_mpoly_ctx.get(names,31)
wt=(1,2,2,2,5,4,6,7)


def make(idx):
    data={}
    for mon,val in E[idx].to_dict().items():
        aa,dd,xx,ss,tt,uu,cc,gg,rr=mon
        assert gg%2==int(idx in (3,4,6,7,9,10)) and not uu
        mm=(aa,dd,xx,rr,ss,tt,cc,gg//2)
        assert mm not in data and int(val.q)%31
        data[mm]=val
    assert len({sum(ii*jj for ii,jj in zip(mm,wt)) for mm in data})==1
    return Q.from_dict(data)


def mod(pp):
    return F.from_dict({mm:int(vv.p)*pow(int(vv.q),-1,31)%31 for mm,vv in pp.to_dict().items()})


exact=[make(idx) for idx in (1,3,4,5,6,7,8,9,10)]
G=list(map(mod,exact))
assert all(pp.degrees()[6]<=1 for pp in exact)
A,D,X,R,S,T,C,H=Q.gens()
assert [pp.derivative(6).subs({0:1,3:0,4:0}) for pp in exact[6:]]==[
    (120*D**3-300*D**2-36*D-H+10)/3,-2*(3*D**2-9*D+3*T-2)/3,
    -2*(-51*D**2+73*D+9*T)/3]


def render(polys,sub,guard=None):
    fields=[v for i,v in enumerate(names) if i not in sub]
    lines=[str(v).replace(' ','') for pp in polys if (v:=pp.subs(sub))]
    if guard:
        fields.append('j')
        lines.append('j*'+guard+'-1')
    return (','.join(fields)+'\n31\n'+',\n'.join(lines)+'\n').encode()


def generate():
    odd=(0,7,4)
    for jet in (False,True):
        pol=G if not jet else [F.from_dict({mm:cc for mm,cc in pp.to_dict().items()
                                  if sum(mm[ii] for ii in odd)<=1}) for pp in G]
        for i0,ix in enumerate(odd):
            for j1 in ((1,2,3,5) if jet else (None,)):
                sub={kk:0 for kk in odd[:i0]}
                sub[ix]=1
                if j1:
                    sub[j1]=1
                for ci in [0,1]:
                    P0=pol if not ci else pol[:3]+[pp.derivative(6) for pp in pol[3:]]
                    dd=sub if not ci else {**sub,6:0}
                    if any(pp.subs(dd).is_constant() and pp.subs(dd) for pp in P0):
                        continue
                    name='g'+str(ix)+str(j1 or 0)+str(ci)
                    if name=='g030':
                        for idx,key in enumerate(names):
                            if idx not in dd:
                                yield name+key,render(P0,dd,key)
                    else:
                        yield name,render(P0,dd)


def deep():
    weights=(1,2,4,0,6,4,6,10)
    def low(pp):
        pp=pp.compose(A,D,X,0*R+1,S*A,T,C,H*A)
        if not pp%A:
            pp=pp//A
        cost=lambda mm: sum(ii*jj for ii,jj in zip(mm,weights))
        kk=min(map(cost,pp.monoms()))
        return mod(Q.from_dict({mm:vv for mm,vv in pp.to_dict().items() if cost(mm)==kk}))
    L0=list(map(low,exact))
    a1,d1,x1,r1,s1,t1,c1,h1=F.gens()
    assert L0[4].derivative(6)==2
    c0=-16*L0[4].subs({6:0})
    M=[pp.compose(a1,d1,x1,r1,s1,t1,c0,h1) for pp in L0]
    z=a1**2
    assert M[0]==7*z**3+12*z*z*d1+7*z*d1**2+22*d1**3
    assert M[7]==22*z**4+18*z**3*d1+6*z*z*d1**2+4*z*z*t1+6*z*d1**3+18*z*d1*t1+7*d1**4+25*d1*d1*t1+28*t1**2
    assert M[8]==23*z**4+7*z**3*d1+28*z*z*d1**2+27*z*d1**3+9*z*d1*t1+25*d1**4+9*d1*d1*t1+22*t1**2
    assert M[0].gcd(M[7].resultant(M[8],5))==1
    assert [M[idx].subs({0:0,1:0,5:0}) for idx in (1,2,3)]==[8*x1,2*s1,h1]
    assert not c0.subs({0:0,1:0})


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--emit',type=Path)
    parser.add_argument('--msolve')
    args=parser.parse_args()
    deep()
    tasks=sorted(generate())
    digest=sha256()
    for name,data in tasks:
        digest.update(name.encode()+b'\0'+data)
    assert len(tasks)==26 and digest.hexdigest()=='5b41b01b006ef7104b651842af94096f602a01346c6c2b05b35099eec36da180'
    print('Finite systems:',len(tasks),'sha256:',digest.hexdigest())
    with tempfile.TemporaryDirectory() as temp:
        work=args.emit or Path(temp)
        work.mkdir(exist_ok=True,parents=True)
        for name,data in tasks:
            src=work/(name+'.in')
            src.write_bytes(data)
            if args.msolve:
                for mode in ('1','2'):
                    dst=work/(name+'.'+mode+'.out')
                    subprocess.run([args.msolve,'-t','1','-l',mode,'-s','15','-g','1',
                                    '-v','0','-f',str(src),'-o',str(dst)],check=True,timeout=45)
                    assert dst.read_text().splitlines()[-1]=='[1]:',name
    if args.msolve:
        print('All exact finite-field runs returned the unit ideal.')
