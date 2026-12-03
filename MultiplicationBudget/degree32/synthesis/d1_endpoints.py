"""Compute the actual horizontal D1 branches above x=0 and x=infinity.

The initial forms use all independent target constants. The optional JSON
only supplies witnesses; all equations and first derivatives are recomputed.
"""
from fractions import Fraction
from pathlib import Path
import json

from flint import fmpq, fmpq_mpoly_ctx, nmod_mpoly_ctx, nmod_poly
from d1_horizontal_upper import universal_rows
from d1_finite_poles import expansion


P=65521
# Entries give integral valuations after adjoining the displayed root of
# the local parameter. The two numbers at the end are the number of
# geometric horizontal lifts and the pole order of Y15 in this scale.
GROUPS=[
    ("zero",1,(-1,-2,0,-3,-1),2,6),
    ("zero",1,(-2,-2,-1,-2,-1),4,5),
    ("zero",3,(-6,-7,-4,-8,-4),18,17),
    ("zero",1,(-2,-4,-3,-6,-3),16,9),
    ("infinity",2,(-3,-7,-4,-8,-4),4,17),
    ("infinity",1,(-3,-2,-2,-4,-2),20,7),
    ("infinity",1,(-4,-2,-3,-6,-3),16,9),
]


def heads(native,group,loss=0,slope=0):
    where,e,weights,count,pole=group
    parent=native[0].context()
    target=fmpq_mpoly_ctx.get(tuple(parent.names()[:5])+("p2","p3","gamma")+tuple(parent.names()[9:]))
    def expand(row):
        records=[]
        for m,c in row.terms():
            a,b,k,l=map(int,m[5:9])
            if where=="zero":
                a,b,k,l=b,a,l,k
            base=sum(i*j for i,j in zip(weights,m))-e*(a+k)
            records.append((tuple(m[:5]),int(base),a,b,k,l,m[9:],c))
        first=min(rec[1] for rec in records)
        def at(level):
            out={}
            for active,base,a,b,k,l,params,c in records:
                gap=level-base
                if gap<0 or gap%e:
                    continue
                loss=gap//e
                for j in range(max(0,loss-a-k),min(loss,b+l)+1):
                    i=loss-j
                    d=expansion(a,k)[a+k-i]*expansion(b,l)[j]
                    if not d:
                        continue
                    key=(i,b+l-j) if where=="infinity" else (b+l-j,i)
                    key=active+key+(j,)+params
                    out[key]=out.get(key,0)+c*fmpq(d.numerator,d.denominator)
            return target.from_dict(out)
        while not (lead:=at(first)):
            first+=1
        return first,lead if not loss else at(first+loss),at(first+e)
    triples=[expand(r) for r in native]
    result=[r for weight,r,nxt in triples]
    last_weight=triples[5][0]
    if count==16:
        assert loss==0
        # Both equations vanish to one higher order after a row operation.
        for later,earlier in ((4,3 if where=="zero" else 2),(5,1 if where=="zero" else 0)):
            ratio=result[later]/result[earlier]
            result[later]=triples[later][2]-ratio*triples[earlier][2]
            assert result[later]
        last_weight+=e
    assert last_weight+(e if where=="zero" or slope else 0)==-pole
    return result


def specialize(rows):
    r=nmod_mpoly_ctx.get(("u","v","s","t","g"),P)
    result=[]
    for f in rows:
        values=[1,1,2]+[3+i for i in range(f.context().nvars()-8)]
        out={}
        for m,c in f.terms():
            a=int(c.numerator)*pow(int(c.denominator),-1,P)%P
            for h,k in zip(values,m[5:]):
                a=a*pow(h,int(k),P)%P
            key=tuple(m[:5])
            out[key]=(out.get(key,0)+a)%P
        result.append(r.from_dict(out))
    return result


def check(slope=0, groups=GROUPS, certificate=None):
    import d1_native_rur as native_check
    # Reuse field arithmetic with a configurable modulus polynomial.
    F=native_check.F
    assert native_check.p==P
    _,native=universal_rows(True,slope=slope)
    doc=certificate or json.loads(Path(__file__).with_name("d1-endpoint-rur.json").read_text())
    assert len(doc)==len(groups)
    totals={"zero":0,"infinity":0}
    horizontal={"zero":0,"infinity":0}
    for group,entry in zip(groups,doc):
        where,e,weights,count,pole=group
        polys=specialize(heads(native,group,slope=slope))
        F.m=nmod_poly(entry["modulus"],P)
        assert F.m.degree()==count and F.m[count]==1
        assert F.m.gcd(F.m.derivative()).degree()==0
        points=[F(nmod_poly(a,P)) for a in entry["point"]]
        def ev(f):
            val=F(0)
            for m,c in f.terms():
                term=F(int(c))
                for x,j in zip(points,m):
                    term*=x**int(j)
                val+=term
            return val
        assert all(not ev(f) for f in polys[:5])
        assert ev(polys[5]).inv()
        assert points[0].inv() and points[1].inv()
        # The primitive element is a known linear form, not an extra
        # coordinate of a covering of the initial system.
        lin=sum((c*x for c,x in zip(entry.get("marker",(1,2,3,4,5)),points)),F(0))
        assert not (lin-F(nmod_poly([0,1],P)))
        jac=[[ev(f.derivative(j)) for j in range(5)] for f in polys[:5]]
        assert native_check.det([row[:] for row in jac]).inv()
        for i in (3,4):
            assert points[i].inv()
        if count!=18:
            assert points[2].inv()
        else:
            # Three leading s-coordinates vanish. Lift the actual system two
            # more orders to prove these points enter the horizontal torus.
            first=specialize(heads(native,group,1,slope))[:5]
            second=specialize(heads(native,group,2,slope))[:5]
            def solve(rhs):
                a=[row[:]+[v] for row,v in zip(jac,rhs)]
                for i in range(5):
                    j=next(j for j in range(i,5) if a[j][i].v.gcd(F.m).degree()==0)
                    a[i],a[j]=a[j],a[i]
                    rec=a[i][i].inv()
                    a[i]=[v*rec for v in a[i]]
                    for j in range(5):
                        if i!=j:
                            c=a[j][i]
                            a[j]=[x-c*y for x,y in zip(a[j],a[i])]
                return [row[-1] for row in a]
            du=solve([-ev(f) for f in first])
            next_rhs=[]
            for f,f1,f2 in zip(polys[:5],first,second):
                val=ev(f2)
                for i in range(5):
                    val+=ev(f1.derivative(i))*du[i]
                    for j in range(5):
                        val+=ev(f.derivative(i).derivative(j))*du[i]*du[j]/2
                next_rhs.append(-val)
            ddu=solve(next_rhs)
            assert F.m.gcd(points[2].v).gcd(du[2].v).gcd(ddu[2].v).degree()==0
        horizontal[where]+=count
        totals[where]+=Fraction(count*pole,e)
        print(where, weights, "simple angular points",count,"pole order",Fraction(pole,e))
    assert horizontal=={"zero":40,"infinity":40}
    assert totals=={"zero":278,"infinity":318}
    print("Generic endpoint contributions:",totals)


if __name__=="__main__":
    check()
