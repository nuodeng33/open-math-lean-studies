"""The two octic 8-by-5 matrices. Exact mixed characteristic certificate."""
import argparse
import subprocess
import tempfile
from hashlib import sha256
from itertools import combinations
from pathlib import Path
from flint import fmpq,fmpq_poly,nmod_poly
from reflection_octic_pencil import (
    a,b,f,g,x,t,u,c,s,r,y,w,n,m,p,q,j,i,k,l,labels,M,P1,ctx,v0,Z,O,dot
)
from reflection_octic_scales import columns,d00,odd

prime=10007
assert all(prime%ii for ii in range(2,101))


def det(mat):
    # bit mask
    dp={0:O}
    for row in mat:
        nxt={}
        for key,val in dp.items():
            for col,entry in enumerate(row):
                if (key>>col)&1 or not entry:continue
                key1=key|(1<<col)
                sgn=(-1)**((key>>col).bit_count())
                nxt[key1]=nxt.get(key1,Z)+sgn*entry*val
        dp=nxt
    return dp.get((1<<len(mat))-1,Z)
lo=[1,2,5,6,7]

def insB(pp,bb=v0):
    return pp.compose(a,bb[0],f,bb[1],x,t,u,c,s,bb[2],y,w,n,m,p,q,j,i,k,l,*labels)

def getmat(bb=v0):
    mat=[]
    for idx in lo:
        pp=insB(d00[idx],bb)
        line=[pp.subs({4:0}).derivative(ii) for ii in (0,2,8,12)]+[pp.derivative(4).derivative(12)]
        assert pp==dot(line,[a,f,s,n,x*(120*a*bb[0]+n)])
        mat.append(line)
    return mat

def replace(mat,ii,col):
    return [row[:ii]+[vv]+row[ii+1:] for row,vv in zip(mat,col)]


def full(pp,bb=v0):
    # 8x5 matrix, (a,f,s,n,force)
    mat=[]
    for ee,dd in zip(d00,pp):
        row=[insB(ee.derivative(ii),bb) for ii in (0,2,8,12)]+[insB(dd,bb)]
        mat.append(row)
    mb=dot(M[0],bb)
    assert mb.derivative(6)==bb[1]
    assert all(vv.degrees()[6]<=1 for rr in mat for vv in rr)
    mm=[[vv*bb[1]-vv.derivative(6)*mb for vv in rr] if ii in (0,4) else rr for ii,rr in enumerate(mat)]
    assert all(vv.degrees()[6]<=0 for rr in mm for vv in rr)
    return mm

def mins(pp,bb=v0):
    mm=full(pp,bb)
    original={}
    for rr in combinations(range(8),5):
        vv=det([mm[ii] for ii in rr])
        assert vv.degrees()[6]<=0
        original[''.join(map(str,rr))]=vv
    return original


def nec(pp):
    mat=getmat()
    force=[insB(pp[idx]) for idx in lo]
    vecs=[det(replace(mat,ii,[-vv for vv in force])) for ii in range(5)]+[det(mat)]
    assert all(not ee or ii in (5,7) for vv in vecs+force for ii,ee in enumerate(vv.degrees()))
    den=120*vecs[0]*v0[0]+vecs[3]
    num=vecs[4]
    assert 6*d00[3]==4*f*g-(120*a*b+n)*(x*x+6*x+6)
    for row,rhs in zip(mat,force):
        assert dot(row,vecs[:5])+rhs*vecs[5]==0
    h3=4*vecs[1]*v0[1]-x*num-6*num-6*den+6*insB(pp[3])*vecs[5]
    def homogenize(vv):
        d=int(vv.degrees()[4])
        coeffs=[vv.subs({4:0})]
        for ii in range(1,d+1):
            vv=vv.derivative(4)/ii
            coeffs.append(vv.subs({4:0}))
        return sum((vv*num**ii*den**(d-ii) for ii,vv in enumerate(coeffs)),Z)
    out=[homogenize(h3)]
    mm=full(pp)
    for idx in (0,4):
        h=dot(mm[idx],vecs[:4]+vecs[5:])
        out.append(homogenize(h))
    assert all(not ee or ii in (5,7) for vv in out for ii,ee in enumerate(vv.degrees()))
    assert all(int(cc.q)%prime for vv in out for cc in vv.to_dict().values())
    return out

def small(vv):
    return vv.total_degree(),vv.degrees()[7],len(vv)


def edge(pp,di):
    it,jc=di
    dic={(mm[5],mm[7]):cc for mm,cc in pp.to_dict().items()}
    high=max(ii*it+jj*jc for ii,jj in dic)
    pp0=sorted((ii,jj,cc) for (ii,jj),cc in dic.items() if ii*it+jj*jc==high)
    return [(int((ii-pp0[0][0])//abs(jc) if jc else (jj-pp0[0][1])//abs(it)),cc) for ii,jj,cc in pp0]

def F(pp0,p0):
    rr=nmod_poly([],p0)
    for ii,cc in pp0:
        rr[ii]=int(cc.p)*pow(int(cc.q),-1,p0)%p0
    return rr


def unit(cf):
    return int(cf.p)%prime!=0 and int(cf.q)%prime!=0

def chart(hh,jj):
    h=max(2*mm[5]+jj*mm[7] for mm in hh.monoms())
    dic={}
    for mm,cc in hh.to_dict().items():
        ll,rr=mm[5],mm[7]
        ss=h-2*ll-jj*rr
        if ss>9:continue
        if ss not in dic:dic[ss]=fmpq_poly([])
        dic[ss][ll+(jj-1)//2*rr]=cc
    return dic

def ev(dic,kk,deg):
    z0=fmpq_poly([0,1])
    return sum((pp(kk)*z0**int(j0) for j0,pp in dic.items() if j0<=deg),fmpq_poly([]))[deg]

def refine(out,jj):
    alph=fmpq(-4,3) if jj==3 else fmpq(-12)
    lst=[chart(hh,jj) for hh in out]
    der=lst[0][0].derivative()(alph)
    assert unit(der)
    yy=fmpq_poly([alph])
    for dd in range(10):
        lhs=ev(lst[0],yy,dd)
        if dd:yy[dd]=-lhs/der
        assert ev(lst[0],yy,dd)==0
        for i0,ll in enumerate(lst[1:]):
            v=ev(ll,yy,dd)
            if v:
                assert unit(v)
                assert (dd,i0)==((1,1) if jj==3 else (9,0))
                assert all(int(cc.q)%prime for cc in yy)
                print('Weight (2,%d), order %d, unit mod %d:'%(jj,dd,prime),int(v.p)*pow(int(v.q),-1,prime)%prime)
                return
    assert False


def newton(pp,tag):
    out=nec(pp)
    print(tag,'degrees, c-degrees and term counts:',list(map(small,out)))
    dic={(int(mm[5]),int(mm[7])):cc for mm,cc in out[0].to_dict().items()}
    normals=[(1,0),(2,3),(1,2),(2,5),(1,4),(0,1)]
    vertices=([(38,0),(38,0),(20,12),(16,14),(11,16),(7,17),(0,17)] if tag=='q'
              else [(54,0),(54,0),(24,20),(20,22),(15,24),(11,25),(0,25)])
    assert all(unit(dic[pt]) for pt in vertices)
    for ii,di in enumerate(normals):
        def wt0(pt):
            return pt[0]*di[0]+pt[1]*di[1]
        h=max(map(wt0,dic))
        assert h==wt0(vertices[ii])==wt0(vertices[ii+1])
        face=sorted(pt for pt in dic if wt0(pt)==h)
        assert face[-1]==vertices[ii] and face[0]==vertices[ii+1]
        if not ii:
            continue
        ff=[F(edge(vv,di),prime) for vv in out]
        gg=ff[0].gcd(ff[1]).gcd(ff[2])
        if di==(2,5) or (di==(2,3) and tag=='q'):
            expected=nmod_poly([12 if di==(2,5) else 4*pow(3,-1,prime)%prime,1],prime)
            assert gg==expected
            refine(out,di[1])
        else:
            assert gg==1


def emit(data,name,order=None):
    names=ctx.names()
    keep=set(ii for vv in data for ii,ee in enumerate(vv.degrees()) if ee>0)
    if order is None:order=list(range(len(names)))
    assert keep<=set(order)
    def line(pp):
        terms=[]
        for mm,cc in pp.to_dict().items():
            cf=int(cc.p)*pow(int(cc.q),-1,prime)%prime
            if cf:terms.append('*'.join([str(cf)]+[names[ii]+('^'+str(mm[ii]) if mm[ii]>1 else '') for ii in order if mm[ii]]))
        return '+'.join(terms)
    ll=[line(pp) for pp in data]
    raw=','.join(names[ii] for ii in order if ii in keep)+'\n'+str(prime)+'\n'+',\n'.join(ss for ss in ll if ss)+'\n'
    return name,raw.encode('ascii')

def charts(ps,nn,ids=(1,3,9)):
    for jj,idx in enumerate(ids):
        sub={ii:0 for ii in ids[:jj]}
        sub[idx]=1
        data=[vv.subs(sub) for vv in ps]
        yield emit(data,nn+str(jj))

def top(pp,idx):
    power=pp.degrees()[idx]
    return ctx.from_dict({mm[:idx]+(0,)+mm[idx+1:]:cc for mm,cc in pp.to_dict().items() if mm[idx]==power})

def make_inputs():
    P,Q=columns()
    for tag,pp in zip(['q','p'],[Q,P]):
        newton(pp,tag)
        chars=[a,f,s,n,m]
        yield from charts([P1[idx] for idx in odd]+[vv+ww*m for vv,ww in zip(d00,pp)]+[xx*yy for ii,xx in enumerate(chars) for yy in chars[ii:]],tag+'sq')
        bb=[b,g,r]
        dd=mins(pp,bb)
        highs=[top(vv,4) for name,vv in dd.items()]
        yield from charts([P1[ii] for ii in odd[1:]]+highs,tag+'x')
        # u infinite
        mm=[[vv.derivative(idx) for idx in [0,2,8,12]]+[ww] for vv,ww in zip(d00,pp)]
        hs=[]
        for rr in combinations(range(8),5):
            vv=det([mm[ii] for ii in rr])
            # The u-top minors also equal the minors after row homogenization at infinity.
            assert vv.degrees()[6]==len({0,4}.intersection(rr))
            assert top(vv,6)==det([[qq.derivative(6) for qq in mm[ii]]
                                   if ii in (0,4) else mm[ii] for ii in rr])
            hs.append(vv)
        yield from charts([P1[ii].subs({3:0}) for ii in odd[1:]]+[top(hh,6).subs({3:0}) for hh in hs],tag+'u',(1,9))


def verify(name,text):
    data=''.join(line for line in text.splitlines() if not line.startswith('#'))
    if 'sq' in name:
        assert data.startswith('[') and data.endswith(']:')
        assert {'a^1','f^1','s^1','n^1','m^1'}<=set(data[1:-2].split(','))
    else:
        assert data=='[1]:',name


def run_solver(directory,name,mode,exe):
    src=directory/(name+'.in')
    dst=directory/(name+'.'+str(mode)+'.out')
    flags=['-t','1','-l',str(mode),'-s','14','-g','1','-v','0']
    subprocess.run([exe,*flags,'-f',str(src),'-o',str(dst)],check=True,timeout=40)
    verify(name,dst.read_text())


def generate():
    jobs=list(make_inputs())
    assert len(jobs)==len(dict(jobs))==16
    dig=sha256()
    for name,data in sorted(jobs):
        dig.update(name.encode()+b'\0'+data)
    assert dig.hexdigest()=='91df9fc2eed36f55f1472d16d830daeb4c5d6670a098bde06bb9fe25a09e99ca'
    print('Six square-zero modules and ten boundary inputs. SHA256:',dig.hexdigest())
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
                print('Both exact modes passed for all 16 inputs.')
