"""Verified paths and rays in the full two-adic tropical intersection."""
from collections import Counter,defaultdict
from fractions import Fraction
from even_axis_two_adic import active_faces,coefficients


def connected():
    supports,faces,weight=active_faces()
    vertices=list(faces);n=len(vertices)
    face=[[set(row) for row in faces[v]] for v in vertices]
    parent=list(range(n))
    def find(i):
        while i!=parent[i]:
            parent[i]=parent[parent[i]];i=parent[i]
        return i
    edges=0
    for i in range(n):
        for j in range(i):
            if all(len(x&y)>=2 for x,y in zip(face[i],face[j])):
                parent[find(i)]=find(j)
                edges+=1
    parts=defaultdict(list)
    for i,q in enumerate(vertices):parts[find(i)].append(q)
    groups=sorted(parts.values(),key=len)
    assert edges==1729 and [(len(p),sum(weight[v] for v in p)) for p in groups]==[(3,8),(176,13646)]
    for block,axis in zip(groups,(2,0)):
        minima=[{i for i,m in enumerate(f) if m[axis]==min(p[axis] for p in f)} for f in supports]
        assert any(all(len(set(a)&b)>=2 for a,b in zip(faces[q],minima)) for q in block)
    return supports,faces,groups


def interval_ties(lines):
    # Each class corresponds to the affine cost of one or more monomials.
    mult=Counter(lines);same={}
    for (a,b) in mult:
        m=b-a
        if m not in same or a<same[m]:same[m]=a
    hull=[]
    for m,a in sorted(same.items(),reverse=True):
        start=None
        while hull:
            old,inter,begin=hull[-1]
            start=Fraction(a-inter,old-m)
            if begin is None or start>begin:break
            hull.pop()
        hull.append((m,a,start if hull else None))
    for i,(m,a,start) in enumerate(hull):
        end=hull[i+1][2] if i+1<len(hull) else None
        if (start is None or start<1) and (end is None or end>0) and mult[a,a+m]<2:return False
    return True


def try_join():
    T,F,groups=connected()
    _,H=coefficients()
    def costs(v):
        d,*w=v
        return [[int(d)*hh+sum(a*b for a,b in zip(m,w)) for m,hh in zip(src,h)] for src,h in zip(T,H)]
    cache={v:costs(v) for g in groups for v in g}
    for x in groups[0]:
        for y in groups[1]:
            if all(interval_ties(zip(q,r)) for q,r in zip(cache[x],cache[y])):
                return x,y
    return None


if __name__=="__main__":
    assert try_join()==((1,-9,-6,-3,-3,-10,2,-2,-7,-2,-6),
                        (1,-4,-4,-2,-2,-6,2,-2,-4,-2,-4))
    print("All 179 positive-weight positions lie in a single unbounded component of the actual tropical preintersection.")
