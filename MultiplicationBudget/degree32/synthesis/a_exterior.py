"""Uniform exterior for the four low A coordinates. Rational certificates.
The decimal strings are only starting points for exact contraction tests.
"""
import sympy as sp
from a_shift_high import K,u,w,g,l,a,b,ee,ctx,one,zero
import a_joint_certificate as j149
import a_joint_211 as j211

def grid(x):
    d=10**48
    return sp.Rational(int(x*d),d)


def certify(label,variables,rows,seed,guards):
    # Krawczyk-style contraction with a uniform absolute Hessian bound.
    x=sp.Matrix([sp.Rational(i) for i in seed.split()])
    fs=[sp.Poly(h,*variables) for h in rows]
    jac=[[h.diff(v) for v in variables] for h in fs]
    def evaluate(x):
        return (sp.Matrix([h.eval(list(x)) for h in fs]),
                sp.Matrix([[h.eval(list(x)) for h in row] for row in jac]))
    for _ in range(3):
        y,T=evaluate(x)
        x=(x-T.inv()*y).applyfunc(grid)
    y,T=evaluate(x)
    inv=T.inv()
    rad=sp.Rational(1,10**21)
    upper=max(1,max(map(abs,x))+rad)
    def lip(h,j):
        return sum(abs(c)*sp.prod(sum(m)-k for k in range(j))*upper**(sum(m)-j)
                   for m,c in h.terms() if sum(m)>=j)
    size=max(sum(map(abs,row)) for row in inv.tolist())
    err=max(map(abs,inv*y))
    slope=size*rad*max(lip(h,2) for h in fs)
    assert err<rad/4 and slope<sp.Rational(1,4)
    ans=[]
    for h in guards:
        p=sp.Poly(h,*variables)
        val=p.eval(list(x))
        assert abs(val)>rad*lip(p,1)
        ans.append(sp.sign(val))
    print(label,"residual and contraction < 1/4, signs",ans)
    return ans


G,k,U,V,Y,L,c=sp.symbols("G k U V Y L c")
xs=(G,k,U,V,Y,L,c)
s0=U-Y-1+2*L
v0=V+1+2*L
r0=-2*k+2*V+2*U-4*L
h0=k+Y+2-6*L


def change(h,unit):
    assert all(not m[5]%2 and not any(m[7:]) and m[0 if unit else 6]==0
               for m in h.monoms())
    return sum(sp.Rational(str(t))*G**m[4]*k**m[6 if unit else 0]*U**m[1]*
               V**m[2]*Y**(m[5]//2)*L**m[3] for m,t in h.to_dict().items())


def joint8():
    f=[change(q,False) for q in j149.build()]
    add=[v0-3*s0-h0,2*(s0-v0),-2*(h0+3*s0)]
    rows=f[:4]+[f[4+i]+add[i]*c for i in range(3)]
    seeds=[
        "0.02453372522563112 0.17309127614320402 0.15614585136125936 -1.187114505280417 0.007326879838292643 -0.02659001634833146 0.030714435848954322",
        "0.5067075246785389 -0.04232485635752057 0.12448391151719977 -1.081707108761483 0.18160716823240253 0.7166215232374693 -0.13393449677006936"]
    for h,i in zip(seeds,(1,-1)):
        signs=certify("149/R8",xs,rows,h,[Y,s0,v0,r0,c])
        assert signs==[1,-i,-i,-1,i]


def joint65():
    f=[change(q,True) for q in j211.F]
    for seed in [
        "-0.022932018342100357 0.08412081603800217 -0.1536601078933554 0.3733871504014894 -0.018108241249453663 0.5662244387459766 -0.14576801409147205",
        "0.01369417557903061 0.0022973587423400195 -0.04863467133931761 -0.7073173598109957 -0.002607009727761686 -0.4747835643468828 0.0002677763699968972"]:
        rows=f[:4]+[f[4]+2*v0*c,f[5]-v0*c,f[6]-(h0.subs(k,U+V-2*L))*c]
        signs=certify("211/R6",xs,rows,seed,[Y,s0,v0,k,c])
        assert signs[:4]==[-1,-1,-signs[4],1]
        yield signs[0]*signs[4]
    seed="3.3126615299345152 2.327136980066558 1.2575797133767925 -2.123705535004394 0.7271900041601962 -0.2703531220907904 44.7402139610673"
    rows=f[:5]+[f[5]+s0*c,f[6]]
    assert certify("211/R5",xs,rows,seed,[Y,s0,v0,k,c])==[1,-1,-1,1,1]


joint8()
assert set(joint65())=={-1,1}

def direct():
    # Exact slopes of the two joint charts. Vary the physical R_j/k.
    args=list(ctx.gens())
    z,y=u-b*b-one+2*l,w+one+2*l
    args[:7]=[one,z,b*y,one-l,g,b,one]
    args[7:34]=[zero]*27
    args[34]=b*(-2*K+2*w+2*u-4*l)
    hh=K+b*b+2-6*l
    def low(j):
        return [f.derivative(j).compose(*args) for f in ee[4:]]
    assert low(27)==[b*(y-3*z-hh),4*b*(z-y),-4*b*(hh+3*z)]
    # For the unit chart retain k in slot a.
    args[:7]=[a,a*z,a*b*y,a*(one-l),a*a*g,b,one]
    args[34]=zero
    hh=w+u-2*l+b*b+2-6*l
    assert low(25)==[2*b*y*a**4,-2*b*y*a**4,-2*b*hh*a**4]
    assert low(24)==[0,2*z*a**4,0]
    assert low(22)==[0,0,2*z*a**4]
    for f in ee:
        for mm in f.monoms():
            if sum(mm[j] for j in (22,24,25,27)):
                assert j149.amplitude(mm)==5
                assert sum(mm[j] for j in (22,24,25,27))==1
                assert not any(mm[j] for j in (23,26,28,29,30,31,32,33))
    assert not any(f.derivative(j) for f in ee[:4] for j in (22,24,25,27))


direct()

def weights():
    import a_linear_quartic as quart
    import a_linear_large as lin
    import a_quadratic_large as quad
    from a_uniform_axis import v,eps,r,V
    # Slot 34 is r; sloped R_j tags are represented by r times their slot.
    low=(27,25,24,22)
    def minwt(poly,wt):
        return min((sum(mm[j]*s for j,s in wt.items()) for mm in poly.monoms()),default=10000)
    for side,rows,expect in [
            (False,lin.rows,[17,17,18,18]),
            (True,quad.rows,[17,18,17,18])]:
        wt={0:(2 if side else 5),1+side:5,37+side:5,40:5,
            **{j:23-j for j in range(7,22)},**{j:51-j for j in range(22,35)}}
        last=6 if side else 7
        for j,w0 in zip(low,expect):
            val=min(minwt(rows[i].derivative(j),wt)+51-j-5 for i in (4,5,last))
            assert val==(2 if side else 3)*w0
        if side:
            assert not rows[4].derivative(24) and not rows[last].derivative(24)
            assert rows[5].derivative(24)==2*eps**6*v[1]
    # Linear order-12 branch. Low slots are inserted as rho^(32-j)*epsilon^3/delta.
    wt={0:5,1:5,34:5,35:9,37:5,**{j:23-j for j in range(7,22)},
        **{j:34-j for j in range(22,34)}}
    for i,f in enumerate(quart.Ge+[quart.F5]):
        if i not in (0,1,3,4,5,7,8):
            continue
        for j,w0 in zip(low,(33,33,36,36)):
            h=f.derivative(j)
            if not h:
                continue
            assert h%r==0
            assert minwt(h//r,wt)+51-j+6-w0>=(9 if i==8 else 14)
        if i in (0,1,3,4,7):
            for j in (2,4):
                assert minwt(f.derivative(j),wt)>=5
    print("Physical thresholds for all moving coefficients checked.")


def last_ratio():
    # Reconstruct the matrix from the original six rows and its complementary seventh.
    from a_polar_25 import m,d,s
    x,p,c=sp.symbols("x p c")
    data=m*sp.Matrix([x,p,1,c])
    rows=[*data[:3],data[3]+data[4],data[5]]
    seed="0.06938492180679678203 0.6073676487667380708 -0.3564070918368913665 -0.3437510574724034595 1.500517236613604705"
    signs=certify("Strict quadratic R5",(x,p,c,d,s),rows,seed,[x,c,s,data[3]])
    assert signs==[1,-1,1,1]


weights()
last_ratio()
