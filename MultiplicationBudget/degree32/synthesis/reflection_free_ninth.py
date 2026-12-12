"""Ninth axis of the eleven-row chart. Generate exact F31 inputs."""
from reflection_free_rows import section,rows,fmpq_mpoly_ctx
from flint import nmod_mpoly_ctx
from pathlib import Path
from hashlib import sha256
from tempfile import TemporaryDirectory
import argparse,subprocess,itertools
ring=fmpq_mpoly_ctx.get(('a','b','d','f','g','x','t','u','c','s','r'))
a,b,d,f,g,x,t,u,c,s,r=ring.gens()
Z=ring.constant(0)
O=ring.constant(1)
Y=[Z]*32+[O]
T,V,W,L,P,h0=section(Y,Z,b,d,f,g,x)
A,B,k,l=V[6],V[5],W[2],W[1]
J=L[3]-k*g-l*f
assert h0==P[11]==0 and J==-20*b**3
assert V[4]*P[11]-P[7]==40*b**3*d-2*f*g/3
_,_,eqs=rows(Y,Z,b,d,f,g,x,t,u,c,s,r)
S7,S6,S5,S3,r11,r10,r9,r7,r6,r5,r3=eqs
R9=r9-A*r11
R7=r7-A*R9-B*r10-V[4]*r11+c*S7
R3=r3-k*r5-l*r6
assert r11.derivative(8)==0


def constant_pole():
    def plug(pp):
        return pp.subs({1:1,5:0,9:0,10:0}).compose(a,b,f*g/60,f,g,x,t,u,c,s,r)
    p1,p2,p3,p4=[plug(pp) for pp in eqs[1:5]]
    e1,e2=g*p1-f*p2,f*p3-(3*f-20)*p1
    for pp in e1,e2,p4:
        assert all(jj in (3,4) or vv==0 for jj,vv in enumerate(pp.degrees()))
    assert e1.resultant(p4,4).gcd(e2.resultant(p4,4))==1

eqs=[S7,S6,S5,S3,r11,r10,R9,R7,r6,r5,R3]
par=(1,0,1,1,1,0,1,1,0,1,1)
R0=nmod_mpoly_ctx.get(('a','h','d','f','v','x','t','u','c','s','r'),31)
A,H,D0,F0,V0,X0,T0,U0,C0,S0,Rr=R0.gens()
def conv(pp,pr,jet=False,rational=False):
    out={}
    for mon,vv in pp.to_dict().items():
        ia,ib,id0,i,j,ix,it,iu,ic,ll,rr=mon
        assert (ib+j+rr)%2==pr
        m=(ia,(ib+j+rr)//2,id0,i,j,ix,it,iu,ic,ll,rr)
        assert ia==0 and int(vv.q)%31 and m not in out
        if jet and sum(m[i] for i in (0,1,3,9))>1:continue
        out[m]=vv if rational else int(vv.p)*pow(int(vv.q),-1,31)%31
    return ring.from_dict(out) if rational else R0.from_dict(out)
def render(polys,sub,guard=None):
    r=[pp.subs(sub) for pp in polys]
    fields=[v for i,v in enumerate(R0.names()) if i not in sub]
    lines=[str(q).replace(' ','') for q in r if q]
    if guard:fields.append('j');lines.append('j*'+guard+'-1')
    return (','.join(fields)+'\n31\n'+',\n'.join(lines)+'\n').encode()
raw=[conv(p,r) for p,r in zip(eqs,par)]
jet=[conv(p,r,True) for p,r in zip(eqs,par)]


weights=(1,3,2,3,2,2,4,4,6,5,4)
exact=[conv(pp,pr,rational=True) for pp,pr in zip(eqs,par)]
for pp in exact:
    assert len({sum(i0*j0 for i0,j0 in zip(m,weights)) for m in pp.monoms()})==1
    assert pp.degrees()[7]<=1 and pp.degrees()[8]<=1

def charts():
    for family in ['h','f','s','d','x','v','t','r']:
        if family in 'hfs':normal={family:1, **{kk:0 for kk in 'hfs'[:'hfs'.index(family)]}}
        else:normal={family:1}
        for start in [''] if family in 'hfs' else ['h','f','s']:
            nm=dict(normal); nm['a']=0
            if start:nm.update({start:1,**{kk:0 for kk in 'hfs'[:'hfs'.index(start)]}})
            ls1=jet if start else raw
            for ui,ci in itertools.product([0,1],repeat=2):
                ls=list(ls1)
                if ui:ls[1:4]=[pp.derivative(7) for pp in ls[1:4]]
                if ci:ls[5:]=[pp.derivative(8) for pp in ls[5:]]
                dd={R0.names().index(k):val for k,val in nm.items()}
                if ui:dd[7]=0
                if ci:dd[8]=0
                if any(pp.subs(dd).is_constant() and pp.subs(dd) for pp in ls):continue
                tag=family+start+str(ui)+str(ci)
                if tag in ('xs10','vs00','rf00'):
                    for jj,key in enumerate(R0.names()):
                        if jj not in dd:
                            yield tag+key,render(ls,dd,key)
                else:
                    yield tag,render(ls,dd)

def exceptional():
    assert 3*exact[0]==2*f*g-60*b*(2*d+x)
    assert exact[1].derivative(7)==f and exact[3].derivative(7)==3*f-20*b
    assert exact[1].derivative(9)==-x and exact[3].derivative(9)==5*x
    assert all(not pol.subs({1:0,3:0,9:0}) for pol in (exact[1],exact[3]))
    assert not (exact[3]+5*exact[1]).subs({3:0})%b
    p7,p6,p5,p3=raw[:4]
    assert p7==11*(2*H*D0+H*X0+F0*V0)
    assert p6.derivative(7)==F0 and p3.derivative(7)==3*F0+11*H
    assert p6.derivative(9)==-X0 and p3.derivative(9)==5*X0
    probe=(p3+5*p6).subs({3:0})
    assert not probe%H
    assert (probe//H).subs({ii:(1 if ii==4 else 0) for ii in range(11)})==8*pow(3,-1,31)%31
    # rf00: h=f*H, s=f*S and r=1. Divide every odd-weight row by f.
    wt=(0,8,2,3,10,6,4,4,6,6,0)
    def low(pp):
        # In this rational ring b,g denote h,v. Scale before reducing mod 31.
        pp=pp.compose(a,b*f,d,f,g,x,t,u,c,s*f,r).subs({10:1})
        if not pp%f:
            pp=pp//f
        def cost(mm):
            return sum(ii*jj for ii,jj in zip(mm,wt))
        m0=min(map(cost,pp.monoms()))
        return R0.from_dict({mm:int(vv.p)*pow(int(vv.q),-1,31)%31
                             for mm,vv in pp.to_dict().items() if cost(mm)==m0})
    want=[22*H*D0+11*V0,2*D0**2+U0,22*D0**3+12*F0**2+30*X0,
          28*D0**2+3*U0,3*D0**3+9*F0**2+2*S0,
          H+23*D0**4+29*D0**2*T0+9*D0*F0**2+30*T0**2,
          4*D0**3+10*F0**2+2*C0,29*D0**2+29*T0,
          15*D0**3+25*D0*T0+23*F0**2+9*C0]
    assert [low(exact[ii]) for ii in (0,1,2,3,4,5,6,7,10)]==want


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--emit',type=Path)
    parser.add_argument('--msolve')
    args=parser.parse_args()
    constant_pole()
    exceptional()
    tasks=sorted(charts())
    digest=sha256()
    for name,data in tasks:
        digest.update(name.encode()+b'\0'+data)
    assert len(tasks)==50 and digest.hexdigest()=='e6dd5958404cb46917433167108c19f9be662cf13dcf18b8d75942049c42dd2d'
    print('Finite systems:',len(tasks),'sha256:',digest.hexdigest())
    with TemporaryDirectory() as temp:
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
