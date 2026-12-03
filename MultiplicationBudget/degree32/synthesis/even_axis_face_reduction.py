"""Laurent-unit elimination on binary leading forms."""
from flint import nmod_mpoly_ctx
from even_axis_two_adic import active_faces
from even_axis_binomial_closure import close


def primitive(p):
    if not p:return p
    terms=p.to_dict();n=len(next(iter(terms)));lo=[min(e[j] for e in terms) for j in range(n)]
    sub={tuple(int(x-y) for x,y in zip(e,lo)):1 for e in terms}
    while len(sub)>1 and all(not any(k%2 for k in e) for e in sub):
        sub={tuple(x//2 for x in e):1 for e in sub}
    return p.context().from_dict(sub)


def eliminate(fs,maxterms=1500,*,pivots=None):
    ring=fs[0].context()
    for _ in range(20):
        fs=[primitive(f) for f in fs if f]
        if any(len(f.to_dict())==1 for f in fs):return [],True
        cands=[]
        for i,f in enumerate(fs):
            for j,d in enumerate(f.degrees()):
                if d!=1:continue
                pp=f.derivative(j)
                if len(pp.to_dict())!=1:continue
                rem=f.subs({j:0});cost=sum((int(p.degrees()[j])+1)*len(p.to_dict())*(len(rem.to_dict())**min(3,int(p.degrees()[j]))) for p in fs)
                cands.append((cost,i,j))
        if not cands:return fs,False
        cost,i,j=min(cands)
        if cost>500000:return fs,False
        pivot=fs[i];p=pivot.derivative(j);q=pivot.subs({j:0})
        new=[]
        for k,g in enumerate(fs):
            if k==i:continue
            n=int(g.degrees()[j]);row=ring.constant(0)
            block={}
            for e,z in g.to_dict().items():
                block.setdefault(e[j],{})[e[:j]+(0,)+e[j+1:]]=z
            for ix,co in block.items():row+=ring.from_dict(co)*q**ix*p**(n-ix)
            if len(row.to_dict())>maxterms:return fs,False
            new.append(row)
        if pivots is not None:
            pivots.append((j,p,q))
        fs=new
    return fs,False


def system_polys(data):
    orders,short,V=data
    assert all(x in (0,1) for x in orders)
    inds=[i for i,o in enumerate(orders) if not o]
    R=nmod_mpoly_ctx.get(tuple(f'x{i}' for i in range(len(inds))),2)
    fs=[]
    for r in short:
        if r:
            pts=[tuple(m[i] for i in inds) for m in r]
            lo=[min(p[i] for p in pts) for i in range(len(inds))]
            fs.append(R.from_dict({tuple(x-y for x,y in zip(m,lo)):1 for m in pts}))
    return fs


if __name__=="__main__":
    T,faces,groups=active_faces()
    for key,face in faces.items():
        if key[0]%2==0:continue
        ps=[[T[i][j] for j in row] for i,row in enumerate(face)]
        bad,data=close(ps)
        if bad:continue
        fs,bad=eliminate(system_polys(data))
        active=set()
        for f in fs:
            active|={j for j,n in enumerate(f.degrees()) if n>0}
        print(groups[key],bad,len(active),len(fs),[len(f.to_dict()) for f in fs],flush=True)
