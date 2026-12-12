"""Secondary valuation on the initial direction, not on a generic fibre.
Default: height and exceptional charts plus the finite open input hash.
Run with --msolve for the last unit ideal or --emit for external replay.
"""
import argparse
from hashlib import sha256
from pathlib import Path
import subprocess
import tempfile

from flint import nmod_mpoly_ctx
from reflection_tenth import (d,f,x,t,O,Z,ctx,ev,lin,S,r11,r10,r9p,r7p,r6,h,q9,
                              substitute,strip,minor,model)

names='abdfgxtucwynmpq'


def mod(poly,fields=(2,5)):
    ring=nmod_mpoly_ctx.get(tuple(names[i] for i in fields),31)
    assert all(deg<=0 or i in fields for i,deg in enumerate(poly.degrees()))
    return ring.from_dict({tuple(m[i] for i in fields):int(v.p)*pow(int(v.q),-1,31)%31
                           for m,v in poly.to_dict().items()})


def leading(poly,weight):
    data=poly.to_dict()
    def order(m):
        return m[2]+weight*m[3]+m[5]
    degree=max(map(order,data))
    return ctx.from_dict({m:v for m,v in data.items() if order(m)==degree})


def infinity(ms):
    for n in (60,2130,-924):
        assert pow(n,15,31)==30
    high=ms[1,2]
    assert high.total_degree()==8
    Q=30*d**2+30*d*x+7*x**2
    V=30*d**2-60*d*x-41*x**2
    assert 27*leading(high,2)==f**6*(Q+10*f)
    tests=[]
    for i,j in [((1,4),(1,3)),((2,4),(2,5)),((3,4),(4,5))]:
        eq=ms[i].resultant(ms[j],6)
        tests.append(strip(strip(eq,f),x))
    assert [r.total_degree() for r in tests]==[23,25,46]
    for r in [high,*tests]:
        assert all(int(v.q)%31 for v in r.to_dict().values())
    w=leading(tests[0],2)
    assert 21257640000000000000000*substitute(w,3,-Q/10,O)==-Q**17*V**2
    assert 21257640000000000000000%31
    H,A,B,C=[mod(leading(pol,1),(2,3,5)) for pol in [high,*tests]]
    common=H.subs({0:1,2:0})
    for pol in (A,B,C):
        common=common.gcd(pol.subs({0:1,2:0}))
    assert common==1
    h1=H.subs({2:1})
    projections=[h1.resultant(pol.subs({2:1}),1) for pol in (A,B,C)]
    common=projections[0].gcd(projections[1]).gcd(projections[2])
    D=mod(d,(2,3,5))
    assert common==D**8+4*D**7+29*D**6+28*D**5+D**4+20*D**3+15*D**2+25
    z=D
    for j in range(1,9):
        z=z**31%common
        if j==4:
            assert common.gcd(z-D)==1
    assert z==D
    print('31: no d,x,f escape; last direction polynomial irreducible of degree eight.')


def zero_f():
    E,L,R=[ev(v).subs({3:0}) for v in (S[6],r10,r6)]
    J=L.derivative(6)
    assert J==R.derivative(8) and R.subs({8:0}).degrees()[6]==3
    jt=mod(J)
    tnum=-L.subs({6:0})
    assert jt.gcd(mod(tnum))==1
    cnum=-substitute(R.subs({8:0}),6,tnum,J)

    def spec(row):
        a=lin(row).subs({3:0})
        return substitute(substitute(a,8,cnum,J**4),6,tnum,J)

    rr=list(map(spec,(S[7],r11,r9p,r7p)))
    e=mod(E)
    v=[e.resultant(mod(strip(minor(rr,i),J)),1) for i in [(0,1,2),(0,1,3)]]
    assert [q.degrees()[0] for q in v]==[99,81]
    assert v[0].gcd(v[1])*9==jt
    cone=mod(30*d*d+30*d*x-6*d+10*x*x-3*x+O*8)
    W=(6*d+3*x-5)/5
    B=(1+15*W)/40
    v=[cone.resultant(mod(row.derivative(1)*B+row.derivative(9)*W),1) for row in rr[1:3]]
    assert [q.degrees()[0] for q in v]==[38,46]
    assert v[0].gcd(v[1])*81==jt**2
    print('31: F=0, gcd J for bounded u, J^2 for unbounded u; J is a unit.')


def zero_x(escaped):
    E=ev(S[6]).subs({5:0})
    num=-E.subs({7:0})
    def spec(row):
        v=substitute(lin(row).subs({5:0}),7,num,f)
        return substitute(v,6,num,2*f) if escaped else v
    rr=list(map(spec,(S[7],S[5],S[3],f*r11+h*r10,q9)))
    high=mod(strip(minor(rr,(0,1,2)),f),(2,3))
    v=ev(r10).subs({5:0})
    checks=[]
    for ii in [(0,1,3),(0,1,4),(0,2,4)]:
        det=minor(rr,ii)
        elim=strip(det if escaped else v.resultant(det,6),f)
        checks.append(high.resultant(mod(elim,(2,3)),1))
    assert [z.degrees()[0] for z in checks]==([77,68,84] if escaped else [122,136,152])
    assert checks[0].gcd(checks[1]).gcd(checks[2])==1
    print('31: x=0, c pole' if escaped else '31: x=0, c integral', 'gcd 1.')


def make_input(low,ms):
    lines=[str(mod(r,(2,3,5,6))).replace(' ','') for r in [low,*ms.values()]]
    return ('j,d,f,x,t\n31\n'+',\n'.join(lines+['j*f*x-1'])+'\n').encode('ascii')


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    action=parser.add_mutually_exclusive_group()
    action.add_argument('--emit',type=Path)
    action.add_argument('--msolve')
    args=parser.parse_args()
    low,ms=model()
    infinity(ms)
    zero_f()
    zero_x(True)
    zero_x(False)
    data=make_input(low,ms)
    digest=sha256(data).hexdigest()
    assert digest=='9d8ab1196552aae72f94be9e8ce333531c3f31642c3fdd5888d41d1e3256cf1d'
    print('Finite open chart SHA-256',digest)
    if args.emit:
        args.emit.write_bytes(data)
    elif args.msolve:
        with tempfile.TemporaryDirectory() as tmp:
            ip=Path(tmp)/'input'
            ip.write_bytes(data)
            for mode in ('1','2'):
                op=Path(tmp)/('basis'+mode)
                subprocess.run([args.msolve,'-f',str(ip),'-o',str(op),'-g','1','-l',mode,
                                '-t','1','-s','15','-v','0'],check=True,timeout=60)
                text=op.read_text('ascii')
                assert 'field characteristic: 31' in text and 'length of basis:      1 element' in text
                assert text.rstrip().endswith('[1]:')
                print('Exact msolve mode',mode,'unit ideal.')
    else:
        print('Input only. Run --msolve for the final unit-ideal check.')


if __name__=='__main__':
    main()
