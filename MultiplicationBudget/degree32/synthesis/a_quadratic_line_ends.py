"""The last quadratic line on the A pencil. Reuse the two weighted charts."""
from itertools import combinations
import sympy as sy
from a_quadratic_line import ke
from a_quadratic_quartic import normal,solve,phys
from a_uniform_axis import V,v,eps as x,U,W,G,J,q,delta,zz,o,sub


def check():
    y=v[5]
    rows=[sub(pp,{1:-1-2*x+y,3:o+x}) for pp in ke[:7]]
    wt={**phys,0:2,5:4,35:12,38:3,34:5}
    init={2:zz,4:zz}
    off={**init,**{j:zz for j in wt}}
    mat=sy.Matrix([[sy.Rational(str(sub(pp.derivative(j),off))) for j in init] for pp in rows[:2]])
    assert mat==-2*sy.eye(2)
    vals,rr,_=solve(rows,wt,17,init,[[-o/2,zz],[zz,-o/2]])
    assert not any(vals[0][:3]) and not any(vals[1][:6])
    cs=[rr[2],[2*a+b for a,b in zip(rr[2],rr[3])],rr[4],rr[5],
        [a-2*b for a,b in zip(rr[6],rr[4])]]
    deg=[11,13,15,15,17]
    assert all(not any(ar[:h]) and ar[h] for ar,h in zip(cs,deg))
    X,Y,Q,R,S,D=sy.symbols("x y q r s d")
    def poly(pp):
        return sum(sy.Rational(str(c))*X**m[0]*Y**m[5]*Q**m[38]*R**m[34]*S**m[20]*D**m[35]
                   for m,c in pp.subs({j:0 for j in phys if j!=20}).to_dict().items())
    heads=[poly(ar[h]) for ar,h in zip(cs,deg)]
    assert [pp.subs({Q:0,S:0}) for pp in (heads[0],heads[1],heads[3])]==[
        -X**3*R-3*X*Y*R,3*X**2*Y*R+3*Y**2*R/2,-R**3/4+6*R*X**3*Y+6*R*X*Y**2]
    gb=sy.groebner([pp.subs({Q:1,S:0}) for pp in heads[:4]]+[R*D],
                   R,D,Y,X,order="grevlex",domain=sy.QQ)
    assert list(gb)==[1]
    odd={2,34,38,40,*range(8,21,2)}
    assert all(not pp.subs({j:0 for j in odd}) for i,pp in enumerate(rows) if i!=1)
    mat=sy.Matrix(heads).jacobian([Q,R,S]).subs({Q:0,R:0,S:0})
    for cut in ({X:1},{X:0,Y:1},{X:0,Y:0,D:1}):
        mm=mat.subs(cut)
        mins=[mm[list(idx),:].det() for idx in combinations(range(4),3)]

        if D not in cut:
            gcd=sy.gcd_list([p.subs(D,0) for p in mins])
            assert sy.Poly(gcd,Y).monic().as_expr()==(Y**2 if X in cut and cut[X]==1 else 1)
        # If D survives then r'=h^17*tau/D so the R column drops.
        Z=sy.Symbol("Z")
        reduced=[mm[list(I),[0,2]].det() for I in combinations(range(4),2)]
        assert list(sy.groebner(reduced+[Z*D-1],Z,Y,D,domain=sy.QQ))==[1]
    print("Singular endpoint, highest-direction and two-column charts checked.")



S=v[20]
Z=v[5]
A=(-v[14]+v[16]*v[21]/2+v[17]*S/2-3*v[19]*S*v[21]/8+v[19]*J/2
   -S**3/8+S*v[21]**3/32-3*v[21]**2*J/8)


def thin():
    inc=(1+2*x)*(U+1+2*x)+4*G-Z
    src=[sub(pp,{3:o+x}) for pp in ke[:7]]
    init={1:-o-2*x,2:zz,34:zz,4:zz}
    c2=x*(2*x+1)*v[21]/2
    c4=-(x-o/2)*(v[19]-v[21]**2/4)-(x+o/2)*v[33]*q
    wt={**phys,38:3,5:6,35:6}
    vals,out,_=solve([*src[:3],inc-c2-c4,*src[3:]],wt,9,init,pole=3)
    assert vals[2][3]==-x*q
    assert not any(any(hh[:9]) for hh in out[4:])
    a,b,c,d=[hh[9] for hh in out[4:]]
    P=c+2*d
    assert P.derivative(5)==2*x**4*S
    cs=[2*x*S*a-q*P,2*S*b-((x-1)*q+S)*P,S*c-(2*q-S)*P]
    # Reduction by delta*q, zero in the associated graded comparison.
    def reduce(z):
        return V.from_dict({mm:c0 for mm,c0 in z.to_dict().items() if not mm[35]*mm[38]})
    assert [reduce(z) for z in cs]==[2*x**3*S*A-x*S**2*delta/2,
        (2*x**2-2*x+1)*S**2*delta/4,(8*x**2+2*x-1)*S**2*delta/2]
    return vals,out



def wide():
    src=[]
    for i,pp in enumerate(ke[:7]):
        dic={}
        for mm,c0 in pp.to_dict().items():
            k=sum(mm[j]*val for j,val in phys.items())
            h=mm[38]+mm[2]+mm[34]-int(i!=1)
            assert k+3*h>=0
            if mm[35] or k+h>10:continue
            key=(*mm[:38],k+h,*mm[39:])
            dic[key]=dic.get(key,0)+c0
        src.append(sub(V.from_dict(dic),{3:o+x}))
    initial={1:-o-2*x,2:(2*x-o)/4,34:-x,4:zz}
    _,res,_=solve(src,{38:1},10,initial)
    assert not any(any(yy[:8]) or yy[9] for yy in res[4:])
    aa=res[5][8]
    assert not res[5][8]+2*res[6][8] and not normal(4*res[4][8]-(x-1)*aa)
    assert len(aa)==115 and aa.subs({j:0 for j in phys})==715*v[3]**6*q**8/8192
    wt=lambda m:sum(m[j]*val for j,val in phys.items())
    assert all(m[0]-m[3]==wt(m)-6 and wt(m)<=9 for m in aa.monoms())
    assert not any(aa.derivative(j) for j in range(7,14))
    assert V.from_dict({m:c for m,c in aa.to_dict().items() if wt(m)==9})==-4*x**3*q**8*A
    bb=res[5][10]+2*res[6][10]
    cc=normal(4*res[4][10]-(x-1)*res[5][10])
    assert bb.derivative(13)==-5*x**2*(2*x+1)*q**10/2
    assert bb.derivative(12)==2*x**2*(2*x+1)*q**10
    assert cc.derivative(13)==-x**2*(x+3)*(2*x-1)*q**10/2
    assert cc.derivative(12)==-2*x**2*(x-1)*(2*x+1)*q**10



    return aa,bb,cc

def wide_signs():
    aa,bb,cc=wide()
    def diag(poly,k):
        out={}
        for m,c in poly.to_dict().items():
            h=sum(m[j]*val for j,val in phys.items())
            i=m[0]-m[3]-h-k
            assert i>=0
            key=(i,0,0,0,m[4],h,*m[6:38],0,*m[39:])
            out[key]=out.get(key,0)+c
        return V.from_dict(out)
    a=diag(aa,-6)
    assert a.derivative(14)==4*Z**9
    h=[o]
    for i in range(1,12):
        val=zz if i==1 else v[23-i]
        h.append((val*Z**i+Z**(i-1)*(o if i==1 else v[35-i])
                  -sum((h[j]*h[i-j] for j in range(1,i)),zz))/2)
    assert sub(8*h[9],{18:J+3*v[20]*v[21]/4})==a
    def collapse(poly):
        assert not poly.derivative(14).derivative(14)
        return poly*a.derivative(14)-poly.derivative(14)*a
    # Replace the two coefficients by the next two square-root slots.
    h10,h11=[sub(h[i],{18:J+3*v[20]*v[21]/4}) for i in (10,11)]
    raw=diag(bb,-9)
    assert not collapse(raw.subs({0:0})-4*h11-2*h10)
    assert not collapse(raw.derivative(0).derivative(0).subs({0:0})/2+10*h10)
    b=collapse(diag(bb,-9))
    c=collapse(diag(cc,-9))
    b0=b.subs({0:0})
    b2=b.derivative(0).derivative(0)/2
    assert b==(2*x+1)*(b0+x*b2/2)
    assert c==(1-x)*(1+2*x)*b0+x*(x+3)*(2*x-1)*b2/10
    assert b0.derivative(12)==8*Z**20 and not b0.derivative(13)
    assert b2.derivative(13)==-20*Z**19 and not b2.derivative(12)
    print("Critical stretch, square root, cubic and two independent coordinates checked.")

def orientation():
 import sympy as sp
 U,W,G,R,d,X,L,r,A,S,tau,z,P,Z=sp.symbols('U W G R d x l rho A S tau z P Z')
 def raw(k,q):
  c=sp.Matrix([k/r**8,k*U/r**14,k*W/r**15,k*(X+1)/r**12,k*k*G/r**24,(r**3*S-q)/(4*r**3),1/r**2])
  return c,c[0]**12*c[1]*r**344/k**26
 # thin
 a=L*P/(2*X)+X**2*A-S*d/4
 b=((X-1)*L+1)*P/2+(2*X**2-2*X+1)*S*d/8
 c=(2*L-1)*P+(8*X**2+2*X-1)*S*d/2
 B=sp.Matrix([a,b,c])
 for thin in (0,1):
  k=r**6*d if thin else r**17*tau/R
  coords,mul=raw(k,r**3*S*L)
  if thin:
   cols=[U,W,G,d,L,X,r]
   # actual [U,W,R,G,Z,d,L,X,r], order C0 C1 C2 coord res E3 E4 E5 E6
   fac=-r**6*r**(-3-36)
   sol={L:0,d:4*X**2*A/S,P:-(2*X**2-2*X+1)*X**2*A}
   piv=sp.Matrix([X*S*L,a,b,c]).jacobian([P,d,L,X])
  else:
   cols=[U,W,R,G,L,X,r]
   fac=r**6*r**(-36)
   sol={L:sp.Rational(1,2),X:-1,d:0,P:4*A,R:r**3*S/2}
   piv=B.jacobian([P,L,X])
  src=sp.factor(coords.jacobian(cols).det())
  denom=sp.factor(mul*src*fac)
  val=sp.factor(piv.det().subs(sol))
  coef=sp.factor((-4*X**3*2*X**4*S*val*(-P/2/r)/denom).subs(sol).subs(U,-1-2*sol.get(X,X)))
  if thin:
   assert denom==S*U*r**83/(2*d**8)
   assert val==A*S**2*X**2*(36*X**2+3*X-1)/4
   assert sp.cancel(coef-131072*A**10*X**27*(2*X**2-2*X+1)*(36*X**2+3*X-1)/(S**6*r**84*(2*X+1)))==0
  else:
   assert denom==-R**6*S*U*r**9/(2*tau**7)
   assert val==2*A**2 and coef==4096*A**3*tau**7/(S**6*r**28)

 # wide cols U,W/q,r/q,G,z,X,r; substitute W,R by W*q,R*q, transform rows with P1,P3,P2
 q=X*r/z
 coords,mul=raw(r**17*tau/(R*q),q)
 coords=coords.subs(W,W*q)
 mul=mul.subs(W,W*q)
 src=sp.factor(coords.jacobian([U,W,R,G,z,X,r]).det())
 # [E4,E5,E6] to [E5,4E4-(x-1)E5,E5+2E6] = -8
 den=sp.factor(src*mul*(-8)/q**(6+8+10+10))
 assert den==-4*R**6*U*r**11*z**24/(tau**7*X**25)
 h=sp.Symbol('h')
 C=5*h*(1-X)*(1+2*X)+X*(X+3)*(2*X-1)
 assert sp.expand(C.subs(X,-h)+4*h*(3*h**2-2))==0
 assert sp.discriminant(C,X)!=0
 assert all(C.subs(X,y)!=0 for y in [0,-sp.Rational(1,2),sp.Rational(1,2),-h])
 print("Jacobians, row multipliers and terminal cubic signs checked.")

if __name__=="__main__":
    check()
    thin()
    wide_signs()
    orientation()
