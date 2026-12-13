"""C wall projections by pole divisors, exact verification."""
from c_wall_pencils import *


def shifted(i):
    args=list(ctx.gens())
    args[0]+=T/4
    args[1]+=Y/4
    args[3]+=D*T/8
    args[4]+=D*Y/8
    rows=[f.compose(*args) for f in family(i)+[plain(qs[1])]]
    if i==1:
        rows[3]-=7*U*rows[0]/4+4*D*rows[1]
        rows[4]-=4*U**2*rows[0]/3+8*U*D*rows[1]/3
    return rows


def project(i):
    for j in range(2,6):
        rows=shifted(i)[:5]
        ss=[sorted({tuple(int(m[k]) for k in range(6) if k!=j)
                    for m in f.monoms()}) for f in rows]
        assert mixed(ss)==[[306,407,666,961,1071,1353],[334,352,698,1042,1037,1419]][i][j]

def part(f,w,n=None):
    def weight(m):return sum(int(i)*j for i,j in zip(m,w))
    mx=max(map(weight,f.monoms()))
    if n is None:n=mx
    assert mx<=n
    return ctx.from_dict({m:k for m,k in f.to_dict().items() if weight(m)==n})

# key, vector, number of places, order of G in the coordinate t
rays_data=[
 [('00',(-1,1,3,2,4,6),17,21),('01',(2,3,4,6,7,8),129,33),
  ('02',(0,1,0,2,1,2),3,11),('03',(1,0,2,3,2,4),45,15),
  ('05',(1,-1,3,4,2,6),3,21)],
 [('12',(0,-1,0,0,1,0),1,3),('13',(1,0,2,3,5,4),1,21),
  ('14',(0,1,0,2,1,2),4,11),('15',(1,0,2,3,2,4),86,15),
  ('16',(0,0,1,2,1,2),2,9),('17',(1,-1,3,4,2,6),17,21),
  ('18',(-1,1,3,2,4,6),3,21),('19',(2,3,4,6,7,8),115,33)]]
def replay_one(entry,rows,w,fixed,n,pw):
    modulus=Poly(entry["modulus"],pr)
    pars={int(j):k0 for j,k0 in entry["fixed"].items()}
    coords=entry["indices"]
    assert modulus.degree()==n and modulus[n]==1
    assert modulus.gcd(modulus.derivative()).degree()==0
    ids=[k0 for k0 in range(6) if k0!=fixed]
    assert sorted(coords) in [ids,ids+[36]] and len(entry["polys"])==len(coords)-1
    assert set(pars)==set(range(37))-set(coords)
    vs=[Poly(q,pr) for q in entry["polys"]]+[Poly([0,1],pr)]
    @lru_cache(None)
    def mon(mm):
        if not any(mm):
            return Poly([1],pr)
        j=next(k for k,i in enumerate(mm) if i)
        return vs[j]*mon((*mm[:j],mm[j]-1,*mm[j+1:]))%modulus
    def ev(f):
        z0=Poly([],pr)
        for mm,k in f.subs(pars).to_dict().items():
            co=int(k.p)*pow(int(k.q),-1,pr)%pr
            z0+=mon(tuple(int(mm[j]) for j in coords))*co
        return z0
    def is_unit(q):
        return q.gcd(modulus).degree()==0

    for j in range(6):
        assert is_unit(ev(ctx.gens()[j]))
    if 36 in coords:
        assert not ev(ctx.gens()[36]*A*B*D*U*Vr*c-1)
    eqs=[part(f,w) for f in rows[:5]]
    assert not any(ev(f) for f in eqs)

    mat=[[ev(f.derivative(j)) for j in sorted(ids)] for f in eqs]
    @lru_cache(None)
    def det(cols):
        if not cols:
            return Poly([1],pr)
        return sum(((-1)**j*mat[len(ids)-len(cols)][i]*det(cols[:j]+cols[j+1:])
                    for j,i in enumerate(cols)),Poly([],pr))%modulus
    assert is_unit(det(tuple(range(len(ids)))))

    assert is_unit(ev(part(rows[-1],w,pw)))
    print(w,n,pw,"all checked")


def rays(i):
    from math import gcd
    rows=shifted(i)
    data=json.loads(Path(__file__).with_name("c-wall-poles.json").read_text())
    tot=[0]*7
    for key,w,n,pw in rays_data[i]:
        assert gcd(*w)==1
        ind=min((k for k in range(6) if w[k]),key=lambda k:abs(w[k]))
        info=data[key]
        assert info["fixed"][str(ind)]==1
        curr=rows.copy()
        if key=="12":
            curr[-1]-=2*Vr**2*rows[3]
        if key=="16":
            curr[-1]+=4*U**3*rows[1]
        replay_one(info,curr,w,ind,n*abs(w[ind]),pw)
        tot=[a+n*max(0,b) for a,b in zip(tot,(*w,pw))]
    print(tot)
    return tot

def verticals():
    G1=qs[1]-q5*c**2*r10+4*t5*c*ps0[0]/3
    G2=qs[1]+q6*c**2*r9-4*t6*c*ps0[1]/3
    for i,gg in enumerate((G1,G2)):
        mask={0:T/4,3:0*one} if i==0 else {1:Y/4,4:0*one}
        idx=4-i
        def tau(f):
            args=list(ctx.gens())
            for j,k0 in mask.items():
                args[j]=k0
            return tr(f).compose(*args)
        gt=tau(g)
        th=tau(theta)
        assert gt.derivative(2)==3*(J-T*Y/8)/2
        assert th.derivative(2)==3*gt/2
        assert gt.degrees()[1-i]==3 and th.subs({2:0}).degrees()[1-i]<=5
        assert gt.derivative(17)==0 and th.derivative(17)==-fmpq(3,2)
        assert not any(f.derivative(j) for f in (gt,th) for j in (18,19,21))
        y7=tau(coef(jred,5,1))
        g2=tau(coef(gg,5,2))
        assert jred.degrees()[5]==1 and gg.degrees()[5]==2
        assert y7.degrees()[idx]==2 and y7.derivative(21)==fmpq(1,2)
        assert coef(y7,idx,2)==[(4*B-Y)/3,-A*Y/6+J/3][i]
        assert not g2.derivative(21)
        assert g2.derivative(18+i)==[4*B-Y,T-4*A][i]
        assert not coef(y7,idx,2).derivative(17)
    print("Six simple D-graph intersections times two simple roots on both walls.")


def spikes():
    for i,wt,caps in [(0,(-3,-1,0,-1,1,3),(0,2,3,3,4,7)),
                      (1,(0,-2,0,1,-1,3),(0,2,3,4,5,8))]:
        args=list(ctx.gens())
        if not i:
            args[0]=(T-A)/4
        args[1]=(Y-B)/4
        def value(f,n):
            return part(tr(f).compose(*args),wt,n).subs({4-i:1})
        rows=[r11,[r10,r9][i],j7,ps0[i],jred,qs[1]]
        z=[value(f,n) for f,n in zip(rows,caps)]
        gt=value(g,0)
        th=value(theta,0)
        assert gt.derivative(2)==3*(J-T*Y/8)/2
        assert not gt.derivative(17) and th.derivative(17)==-fmpq(3,2)
        assert z[0]==2*([U,Vr][i]-th)/3 and z[2]==-c*gt
        if not i:
            L=coef(z[3],5,1)-B
            assert L.derivative(14)==fmpq(1,2) and not gt.derivative(14)
            assert not any(L.derivative(j) for j in (0,1,3,4,5))
            assert z[1]==-U*c+one/3
            assert z[3]==c*(-3*A*c/4+B+L)
            assert z[4]==-c*(B+2*L)/3
            assert z[5]==c**2*(A*c-B*U*c-2*B-2*L)
        else:
            assert z[1]==-Vr*c-Y/24
            assert z[3]==c*(A*Y/2-J-3*B*c/4)
            assert z[4]==c*(-A*Y/6+J/3)
            assert z[5]==c**2*((T-4*A)*Vr*c+A*Y-B*c-2*J)
    print("Spike heads complete, pole orders 7 and 8.")

def tail(f,w,n):
    def weight(m):return sum(int(i)*j for i,j in zip(m,w))
    return ctx.from_dict({m:k for m,k in f.to_dict().items() if weight(m)==n}).subs({3:1})


def chart4(row,cap):
    wt=(0,0,0,1,0,1)
    assert max(sum(int(i)*j for i,j in zip(m,wt)) for m in row.monoms())<=cap+1
    h0=tail(row,wt,cap+1)
    h1=tail(row,wt,cap)
    args=list(ctx.gens())
    args[1]=-Y/20
    # Evaluate at c=kappa; clear denominators by (4Y)^3.
    def evk(f):
        ff=f.compose(*args)
        return sum((coef(ff,5,j)*(10*J-T*Y)**j*(4*Y)**(3-j) for j in range(4)),0*one)
    assert not evk(h0) and h1.degrees()[5]<=3 and h0.degrees()[5]<=3
    return evk(h1)+B*evk(h0.derivative(1))+c*evk(h0.derivative(5))


def four_more():
    rows=shifted(1)
    tests=[*rows[:4],rows[4]-2*U*rows[3]/3,rows[-1]+4*U**3*rows[1]]
    m4=[chart4(f,n) for f,n in zip(tests,[1,1,1,2,2,4])]
    # No change of the general row bounds. At the rational sample all
    # four solutions are simple, and G is nonvanishing on every one.
    a0,b0,d0,v0,k0=sp.symbols('a b d v k')
    xs=[a0,b0,d0,1,v0,k0]
    pt={j:int(j in (6,7,8)) for j in range(6,37)}
    e=[sum(sp.Rational(str(cc))*sp.prod(x**int(r0) for x,r0 in zip(xs,m[:6]))
           for m,cc in f.subs(pt).to_dict().items()) for f in m4]
    for n,q0 in enumerate([v0,b0,k0]):
        assert e[n].diff(q0).is_number and e[n].diff(q0)
        sol=sp.solve(e[n],q0)[0]
        e=[sp.expand(g0.subs(q0,sol)) for g0 in e]
    p0,p1,p2=e[3:]
    assert p0==48*a0**2-168*a0+104 and sp.discriminant(p0,a0)
    assert sp.degree(p1,d0)==2 and p1.coeff(d0,2)==52*a0-91
    for z in [p1.coeff(d0,2),sp.discriminant(p1,d0),sp.resultant(p1,p2,d0)]:
        assert sp.resultant(p0,z,a0)
    print("Four further simple centers, each contributing four poles counted with multiplicity.")


def remaining():
    z=shifted(1)
    # U' and c are bounded. Rule out D infinite by scaling V' against D.
    w=(0,0,1,0,1,0)
    assert z[1].degrees()[4]==1
    assert part(z[0],w,2).subs({2:1})==15*A*B/8-15*A*Vr/4+3*T*Y/32-3*J/4
    assert part(z[1],w,3).subs({2:1})==35*B/16-15*Vr/8
    assert part(z[3],w,4).subs({2:1})==-35*B/16+5*Vr/2
    # V' infinite, D bounded. The reduced five heads are triangular.
    assert coef(z[2],4,2)==-3*B and z[2].degrees()[4]==2
    q=[part(f,(0,-1,0,0,1,0),n).subs({4:1}) for f,n in zip(z,[1,1,1,2,3])]
    for l0,j,fac,after in [(3,0,-3*Y/8,[1,2,3,5]),(4,2,2,[1,3,5]),
                            (0,3,fmpq(3,2),[1,5]),(1,5,fmpq(3,2),[1]),(2,1,-3,[])]:
        assert q[l0].derivative(j)==fac and not any(q[l0].derivative(k0) for k0 in after)
    print("No missed places for D or V'.")


if __name__=="__main__":
    verticals()
    spikes()
    four_more()
    remaining()
    for i in (0,1):
        project(i)
        t=rays(i)
        add=[[0,0,0,0,1,15,31],[0,0,0,5,0,19,48]][i]
        total=[x+y for x,y in zip(t,add)]
        assert total==[[306,407,666,961,1071,1353,5416],[334,352,696,1042,1035,1419,5639]][i]
        print("Wall",i+1,"degree table:",total)
    assert 5416+5639+1251==12306
