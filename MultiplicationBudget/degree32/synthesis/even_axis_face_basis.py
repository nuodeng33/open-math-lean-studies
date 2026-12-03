"""Low-degree Laurent consequences over F2. Stop as soon as an exact obstruction is found."""
from collections import Counter
import heapq
from flint import nmod_mpoly_ctx,nmod_poly
from even_axis_face_reduction import active_faces,close,system_polys,eliminate,primitive


def unit_test(f):
    dd=f.to_dict()
    if len(dd)==1:return True
    # Any Laurent progression specializes to a single nonzero residue variable.
    from math import gcd
    p=list(dd);a=p[0];vec=tuple(int(x-y) for x,y in zip(p[1],a));g=gcd(*vec)
    j=next(i for i,m in enumerate(vec) if m)
    vec=tuple(m//g for m in vec)
    powers=[]
    for m in p:
        power,rem=divmod(int(m[j]-a[j]),vec[j])
        if rem or any(x-y!=power*z for x,y,z in zip(m,a,vec)):return False
        powers.append(power)
    l=min(powers);h=max(powers)
    P=nmod_poly([int(i in powers) for i in range(l,h+1)],2)
    return all(f.degree()%2==0 for f,_ in P.factor()[1])


def short_basis(fs,degree_cap=15,pair_cap=1000):
    active=[j for j in range(len(fs[0].context().gens())) if any(f.degrees()[j]>0 for f in fs)]
    R=nmod_mpoly_ctx.get(tuple(f'v{i}' for i in active),2,ordering='degrevlex')
    initial=[R.from_dict({tuple(m[i] for i in active):c for m,c in f.to_dict().items()}) for f in fs]
    def normal(p):
        for it in range(25):
            orig=p
            for f in base:
                p=p%f
                if not p:return p
            z=primitive(p)
            if z==orig:return z
            p=z
        return p
    base=[];lm=[];pairs=[]
    def insert(f):
        f=normal(f)
        if not f:return False
        if unit_test(f):return True
        if len(base)>150 or len(f.to_dict())>300 or f.total_degree()>degree_cap:return False
        l=tuple(map(int,f.monomial(0)));j=len(base)
        for i,k in enumerate(lm):
            h=tuple(max(x,y) for x,y in zip(k,l))
            if sum(h)<=degree_cap:
                heapq.heappush(pairs,(sum(h),len(f.to_dict())+len(base[i].to_dict()),i,j,h))
        base.append(f);lm.append(l)
        return False
    for f in sorted(initial,key=lambda p:(int(p.total_degree()),len(p.to_dict()))):
        if insert(f):return True,len(base)
    for step in range(pair_cap):
        if not pairs:break
        _,_,i,j,h=heapq.heappop(pairs)
        A=R.from_dict({tuple(x-y for x,y in zip(h,lm[i])):1})
        B=R.from_dict({tuple(x-y for x,y in zip(h,lm[j])):1})
        if insert(A*base[i]+B*base[j]):return True,len(base)
    return False,len(base)


def main():
    T,faces,groups=active_faces()
    counts=Counter()
    remaining=[]
    for key,face in faces.items():
        if not key[0]%2:
            counts["even denominator"]+=1
            continue
        bad,data=close([[T[i][j] for j in row] for i,row in enumerate(face)])
        if bad:
            counts["binomials"]+=1
            continue
        fs,bad=eliminate(system_polys(data))
        if bad:
            counts["unit pivot"]+=1
            continue
        bad,_=short_basis(fs,degree_cap=13,pair_cap=200)
        if bad:
            counts["ideal consequence"]+=1
            continue
        remaining.append((key,groups[key]))
    assert counts=={"even denominator":94,"binomials":63,"unit pivot":12,"ideal consequence":2}
    assert sorted(v for _,v in remaining)==[16,16,32,36,42,64,118,1666]
    assert all(key[0]==1 for key,v in remaining)
    assert sum(groups.values())==13654
    print("179 positive mixed positions: odd local degrees excluded at 171; the remaining eight have weights",
          sorted(v for key,v in remaining))

if __name__=="__main__":
    main()
