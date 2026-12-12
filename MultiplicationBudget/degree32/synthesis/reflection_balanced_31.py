"""Weighted boundary certificate for balanced monomial sources.
Generate characteristic-zero equations before taking any initials or reducing.
Default does not call msolve. See reflection-balanced-31.md.
"""
import argparse
from pathlib import Path
import subprocess
from hashlib import sha256
from tempfile import TemporaryDirectory
from flint import fmpq_mpoly_ctx, nmod_mpoly_ctx
from reflection_monomial import build,a,b,f,g,c

NAMES=('a','h','d','f','v','x','t','u','c')
Q=fmpq_mpoly_ctx.get(NAMES)
Fp=nmod_mpoly_ctx.get(NAMES,31)
A,H,D,F,V,X,T,U,C=Q.gens()
O=Q.constant(1)
Z=Q.constant(0)
ODD=(0,1,3)
OUTER=(1,3,2,3,2,2,4,4,6)
INNER=(1,7,2,5,0,2,4,4,6)
DEG=(5,7,6,7,9,11,10,11,13,12,13)
IE=(5,7,4,5,7,11,8,9,13,10,11)


def weight(m,w):
    return sum(int(i)*j for i,j in zip(m,w))


def mod(pp):
    return Fp.from_dict({m:int(co.p)*pow(int(co.q),-1,31)%31 for m,co in pp.to_dict().items()})


def original():
    _,V8,_,_,_,_,_,_,_,S,R=build()
    r11,r10,r9,r7,r6,r5,r3=R
    r9p=r9-V8[6]*r11
    r7p=r7-V8[6]*r9p-V8[5]*r10-V8[4]*r11+c*S[7]
    pols=[S[7],S[6],S[5],S[3],r11,r10,r9p,r7p,r6,r5,r3]

    def convert(pp,r):
        # v=G/b, h=b^2, divide by b in the odd physical slots.
        out={}
        for (ia,ib,id0,i,j,ix,it,iu,ic),val in pp.to_dict().items():
            assert (ib+j)%2==r
            m=(ia,(ib+j)//2,id0,i,j,ix,it,iu,ic)
            out[m]=out.get(m,0)+val
        return Q.from_dict(out)

    rows=[convert(pp,r) for pp,r in zip(pols,(1,0,1,1,1,0,1,1,0,1,1))]
    for i,pp in enumerate(rows):
        assert all(weight(m,OUTER)==DEG[i] for m in pp.to_dict())
        assert pp.degrees()[8]<=1 and pp.degrees()[7]<=1
        assert all(int(val.q)%31 for val in pp.to_dict().values())
        if i<4:
            assert pp.derivative(8)==0
        else:
            assert pp.derivative(7)==0
    assert [r.derivative(7) for r in rows[:3]]==[Z,F,V]
    assert [r.derivative(8) for r in rows[4:8]]==[
        -40*A*X,F*X,V*X,X*(100*A**3-120*A*D-20*A*X-20*H)]
    return rows


def project(rows,up,cp):
    out=list(rows)
    if up:
        for i in (1,2,3):
            out[i]=rows[i].derivative(7)
    if cp:
        # The last symbol c now stands for x*c, NOT c.
        for i in range(4,8):
            assert not rows[i].derivative(8)%X
            out[i]=rows[i].subs({8:0})+C*(rows[i].derivative(8)//X)
        for i in (8,9,10):
            out[i]=rows[i].derivative(8)
    return out


def jets(rows):
    out=[]
    for i,pp in enumerate(rows):
        data=pp.to_dict()
        assert all(sum(m[j] for j in ODD)%2==DEG[i]%2 for m in data)
        out.append(Q.from_dict({m:v for m,v in data.items()
                                if sum(m[j] for j in ODD)==DEG[i]%2}))
    return out


def inner(rows,cp):
    # v=1 exactly. When c escapes, coefficient of c is used in the last 3 rows.
    for i,pol in enumerate(rows):
        pol=pol.subs({4:1})
        assert all(weight(m,INNER)>=IE[i] for m in pol.to_dict())
    w=INNER if not cp else INNER[:-1]+(8,)
    ans=[]
    for i,pol in enumerate(project(rows,False,cp)):
        data=pol.subs({4:1}).to_dict()
        order=IE[i]-(6 if cp and i>=8 else 0)
        assert all(weight(m,w)>=order for m in data)
        ans.append(Q.from_dict({m:v for m,v in data.items() if weight(m,w)==order}))
    return ans

def t_corner(rows):
    r=jets(rows)
    assert r[6].subs({2:0,5:0,6:1})==-V
    assert r[9].subs({2:0,4:0,5:0,6:1})==-8
    assert jets(project(rows,False,True))[9].subs({2:0,5:0,6:1})==-2*V
    for up in (False,True):
        s=[pol.subs({2:0,4:0,5:0,6:1}) for pol in jets(project(rows,up,True))]
        assert s[8]==-2*F and s[4]==-40*A*C and s[10]==40*H-6*F

    # h=a*h', f=a*f', c=1/e, x=e*eta. Variables h,f,x,c now stand
    # for h',f',eta,e. Multiply by e in the last three rows only.
    weights=(1,2,2,6,6,4,0,0,6)
    first=[]
    for idx in (0,4,5,6,7,8,9,10):
        data={}
        for (i,j,k,l,m,n,_,_,s),co in rows[idx].subs({6:1}).to_dict().items():
            mon=(i+j+l-DEG[idx]%2,j,k,l,m,n,0,0,n-s+int(idx>=8))
            assert min(mon)>=0
            data[mon]=data.get(mon,0)+co
        data={m:v for m,v in data.items() if v}
        low=min(weight(m,weights) for m in data)
        first.append(Q.from_dict({m:v for m,v in data.items() if weight(m,weights)==low}))
    assert first[4]==-100*A**2+20*H+120*D
    out=[]
    for pp in first:
        value=Z
        for m,co in pp.to_dict().items():
            e=list(m)
            e[1]=0
            value+=Q.from_dict({tuple(e):co})*(5*A**2-6*D)**m[1]
        out.append(mod(value))
    expected=[
        13*A**4+5*A**2*D-4*D**2,18*A**4+26*A**2*D+4*D**2-9*X,
        15*A**6+16*A**4*D+7*A**2*D**2+21*D**3-F,
        15*A**6+17*A**4*D+18*A**2*D**2+9*D**3-V,Z,
        15*A**6+16*A**4*D+7*A**2*D**2+21*D**3-2*F-8*C,
        18*A**6+11*A**4*D+29*A**2*D**2+9*D**3-2*V-8*C,Z]
    assert out==list(map(mod,expected))
    assert mod(13*A**4+5*A**2*D-4*D**2).gcd(mod(3*A**6-7*A**4*D+12*D**3))==1
    print('t-only corner: exact coefficients and final binary gcd 1.')


def pivots(indices):
    for j,i in enumerate(indices):
        yield i,{k:0 for k in indices[:j]}|{i:1}


def generate(rows):
    for up in (0,1):
        for cp in (0,1):
            s=project(rows,up,cp)
            fixed=({7:0} if up else {})|({5:0} if cp else {})
            for i,sub in pivots(ODD):
                yield f'raw{up}{cp}_{i}',s,sub|fixed
                for j,sub2 in pivots((2,5)):
                    if cp and j==5:
                        continue
                    yield f'odd{up}{cp}_{i}{j}',jets(s),sub|sub2|fixed
    for cp in (0,1):
        s=inner(rows,cp)
        fixed={4:1}|({5:0} if cp else {})
        assert s[2].subs({0:0,1:0,2:0,3:0,5:0,6:0})==U
        for i,sub in pivots(ODD):
            yield f'v{cp}_{i}',s,sub|fixed
            for j,sub2 in pivots((2,5,6)):
                if cp and j==5:
                    continue
                yield f'vodd{cp}_{i}{j}',jets(s),sub|sub2|fixed


def encode(rows,sub):
    names=[name for i,name in enumerate(NAMES) if i not in sub]
    polys=[mod(pp.subs(sub)) for pp in rows]
    text=[str(p).replace(' ','') for p in polys if p]
    return (','.join(names)+'\n31\n'+',\n'.join(text)+'\n').encode('ascii')

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    mode=parser.add_mutually_exclusive_group()
    mode.add_argument('--emit',type=Path)
    mode.add_argument('--msolve')
    args=parser.parse_args()
    rows=original()
    t_corner(rows)
    cases={key:encode(sys,sub) for key,sys,sub in generate(rows)}
    assert len(cases)==51
    dig=sha256()
    for key,data in sorted(cases.items()):
        dig.update(key.encode('ascii')+b'\0'+data)
    assert dig.hexdigest()=='8296389bd45f93086e6482844382fea089a7fac36d3a9df961ee5172403456e7'
    print('51 systems, combined SHA-256',dig.hexdigest())
    if args.emit:
        args.emit.mkdir(parents=True,exist_ok=True)
        for key,data in cases.items():
            (args.emit/(key+'.in')).write_bytes(data)
    elif args.msolve:
        with TemporaryDirectory() as tmp:
            for k,data in cases.items():
                ip=Path(tmp)/(k+'.in')
                ip.write_bytes(data)
                for method in ('1','2'):
                    op=Path(tmp)/(k+method+'.out')
                    subprocess.run([args.msolve,'-f',str(ip),'-o',str(op),'-g','1',
                                    '-l',method,'-t','1','-s','15','-v','0'],check=True,timeout=60)
                    result=op.read_text('ascii')
                    assert 'field characteristic: 31' in result
                    assert 'length of basis:      1 element' in result
                    assert result.rstrip().endswith('[1]:'), (k,method)
            print('All 51 systems checked by both exact linear algebra modes.')
    else:
        print('Input generation only. Run with --msolve for all unit ideal checks.')


if __name__=='__main__':
    main()
