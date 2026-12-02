"""Mixed-volume upper bound for the e=3 residue map.

python-flint expands the rational coefficients with all free targets symbolic.
NumPy/SciPy only propose vertices and facet simplices. Integer support,
supporting inequalities, the complete face lattice and all normalized simplex
volumes are checked independently before accepting a mixed volume.
"""
from functools import lru_cache
from itertools import combinations
from math import factorial, gcd
import numpy as np
from scipy.spatial import ConvexHull
from flint import fmpq_mpoly_ctx, fmpz_mat


def supports(oriented_shift=True):
    independent = [j for j in range(2,18) if j not in (3,5)]
    ctx = fmpq_mpoly_ctx.get(tuple(["chi","x","d","S","g"]+["Y"+str(i) for i in independent]))
    chi,x,direction,small,g,*parameters = ctx.gens()
    one,zero=ctx.constant(1),ctx.constant(0)
    Y={j:a for j,a in zip(independent,parameters)}
    Y.update({0:one,1:zero,3:2*one,5:3*g-2*Y[2]})
    A=g-Y[2]-chi
    k=(Y[2]-3*A)/2
    h=chi-A+2*k
    d=(chi*x-direction)/2 if oriented_shift else direction
    s=small+A*A+3*d
    v=chi*x-2*d
    v6=x*small-d*(2*k-A)
    def series(c2,c1,n):
        c={2:A,4:s,5:chi,6:c2,7:c1}
        inv=[one]; W=[one]; tau=[one]
        for j in range(1,n+1):
            inv.append(Y[j]-sum((u*inv[j-i] for i,u in c.items() if i<=j),zero))
            W.append((inv[j]-sum((W[i]*W[j-i] for i in range(1,j)),zero))/2)
            if j<=9:
                tau.append(W[j]-sum((u*tau[j-i] for i,u in c.items() if i<=j),zero))
        return W,tau
    _,base=series(zero,zero,7)
    c2=(base[6]-v6)*2/3
    c1=(base[7]-v)*2/3
    W,T=series(c2,c1,17)
    assert T[6]==v6 and T[7]==v
    f=T[9]+A*v-x*(c1-A*chi)+d*(2*k-chi+3*x)
    rows=[(f,zero),(W[13],zero),(h*W[14]-2*x*x*d*d*(x*x+v),-h*v6/2),
          (W[15],-v/2),(W[17]+W[14],(f-T[9]-v6)/2)]
    return [sorted({tuple(map(int,k[:4]))+(i,) for i,poly in enumerate(row) for k in poly.to_dict()})
            for row in rows]


def affine_coordinates(points):
    """Exact injective coordinate projection on the affine span."""
    if len(points)==1:
        return []
    rows=[[p[i]-points[0][i] for i in range(len(p))] for p in points[1:]]
    # A few independent rows suffice for coordinate selection in small dimension.
    data=[]; r=0
    for row in rows:
        k=fmpz_mat(data+[row]).rank()
        if k>r:data.append(row);r=k
        if r==len(row):break
    for cols in combinations(range(len(points[0])),r):
        if fmpz_mat([[row[j] for j in cols] for row in data]).det():return list(cols)
    raise AssertionError("no affine basis")


def det(mat):
    return int(fmpz_mat(mat).det())


def certified_hull(allpoints, compute_volume=False):
    """All topology is checked using true face incidences and exact ranks."""
    allpoints=sorted(set(allpoints)); dim=len(allpoints[0])
    cols=affine_coordinates(allpoints)
    rank=len(cols)
    if rank<=1:
        return list(dict.fromkeys([allpoints[0],allpoints[-1]])),0
    allproj=np.array([[p[j] for j in cols] for p in allpoints],dtype=np.int64)
    proposal=ConvexHull(allproj)
    ids=list(map(int,proposal.vertices)); points=[allpoints[i] for i in ids]
    loc={i:j for j,i in enumerate(ids)}
    proj=allproj[ids]
    # Construct candidate exact facet normals from Qhull's proposal.
    seen=set()
    for simplex in proposal.simplices:
        face=allproj[simplex]
        edges=face[1:]-face[0]
        n=tuple((-1)**j*det(np.delete(edges,j,axis=1).tolist()) for j in range(rank))
        g=gcd(*n)
        if not g:continue
        n=tuple(j//g for j in n)
        rhs=sum(int(x)*j for x,j in zip(face[0],n))
        if n<tuple(-x for x in n):
            n=tuple(-x for x in n);rhs=-rhs
        seen.add((n,rhs))
    facets=set()
    for n,rhs in seen:
        # Explicit int64 overflow bound for this integer dot product.
        assert sum(abs(a) for a in n)*int(np.max(np.abs(allproj)))+abs(rhs)<2**62
        vals=allproj@np.array(n,dtype=np.int64)-rhs
        assert (vals<=0).all() or (vals>=0).all()
        facets.add(frozenset(loc[i] for i in ids if vals[i]==0))
    facets=tuple(facets); whole=frozenset(range(len(points)))

    @lru_cache(None)
    def face_rank(F):
        return len(affine_coordinates([points[i] for i in sorted(F)]))
    @lru_cache(None)
    def lower(F):
        d=face_rank(F)
        if d==0:return ()
        if d==1:
            pp=sorted((points[i],i) for i in F)
            return (frozenset([pp[0][1]]),frozenset([pp[-1][1]]))
        candidates={F&G for G in facets if F&G and F&G!=F}
        result=tuple(g for g in candidates if len(g)>=d and face_rank(g)==d-1)
        assert result
        degree={}
        for G in result:
            for H in lower(G):degree[H]=degree.get(H,0)+1
        assert degree and set(degree.values())=={2}
        return result

    # Induction: every codimension-one candidate is a true facet of this
    # face; each ridge of each candidate has its second neighboring facet.
    # The facet adjacency graph of a polytope is connected. This closes
    # the facet list without making an exactness assumption on Qhull.
    lower(whole)
    # Every input point is in all certified halfspaces and all vertices
    # lie in the input, so both convex hulls agree.
    if not compute_volume or rank<dim:
        return points,0
    @lru_cache(None)
    def triangulate(F):
        if face_rank(F)==0:return ((next(iter(F)),),)
        j=min(F,key=lambda i:points[i])
        return tuple((j,)+S for G in lower(F) if j not in G for S in triangulate(G))
    volume=0
    for S in triangulate(whole):
        q=points[S[0]]
        volume+=abs(det([[b-a for a,b in zip(q,points[i])] for i in S[1:]]))
    return points,volume


def main():
    shapes=supports()
    assert list(map(len,shapes))==[14,31,121,56,86]
    # In the other verification the third and fourth active coordinates
    # are reversed; T5=-2*l*v there, a unit scaling on the torus.
    other_order=[[tuple(k[i] for i in (0,1,3,2,4)) for k in row] for row in shapes]
    for normals,expected,dimension in [
            ([(1,-1,1,0,0)],[(-1,),(0,),(-4,),(0,),(-1,)],4),
            ([(0,1,0,1,-1),(0,0,-1,0,-3)],[(0,-1),(0,-2),(0,-4),(0,-3),(0,-3)],3)]:
        spans=[]
        for row,mn in zip(other_order,expected):
            values=[tuple(sum(x*y for x,y in zip(k,n)) for n in normals) for k in row]
            assert tuple(map(min,zip(*values)))==mn
            exposed=[k for k,v in zip(row,values) if v==mn]
            assert exposed
            spans.extend(tuple(a-b for a,b in zip(k,exposed[0])) for k in exposed)
        assert fmpz_mat(spans).rank()==dimension
    print("Toric boundaries: exact transverse minima and common face dimensions 4, 3.")
    hulls={}; nums=[];total=0
    for k in range(1,6):
        for ids in combinations(range(5),k):
            if k==1:
                data=shapes[ids[0]]
            else:
                data=[tuple(x+y for x,y in zip(a,b)) for a in hulls[ids[:-1]] for b in hulls[(ids[-1],)]]
            verts,volume=certified_hull(data,True)
            hulls[ids]=verts;nums.append(volume)
            total+=(-1)**(5-k)*volume
    assert total==243*factorial(5)
    print("universal support sizes",list(map(len,shapes)))
    print("normalized volumes by subset order",nums)
    print("BKK bound",total//factorial(5))


if __name__=="__main__":main()
