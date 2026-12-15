"""First jets in the transverse variable t and exact modular utilities."""
from sympy import S, symbols, expand, Poly
from flint import nmod_mat,nmod_poly
import random
ma=list(symbols("m0:15"))+[S.Zero,S.One]
T,O,N,z,M,y,x=[ma[i] for i in (7,9,10,11,12,13,14)]
deg=[3,*range(5,31)]
ell=[0,1,2,3,4,5,6,8]
low=[i for i in deg if i<=24 and i!=23]
nn=list(symbols("n0:7"))
U,V,W=nn[6],nn[5],nn[3]
j,Q,b,h,r,t,w=symbols("j Q b h r t w")
def jet(name):
    J={}
    na=nn+[0,j,0,0,0,t*Q]
    fixed=Q
    if name=="L":
        na[9]=Q*(t*y-1)
        na[10]=t*Q*(x-b)
        na[7]=Q*(2*b-x)+t*Q*(z-b*y)
        J={3:h,6:-t*h,5:-2*j*t*h/Q}
        aux=[j,Q,b,h]
    elif name=="K0":
        na[10]=Q*(t*x-1)
        na[9]=t*Q*(y-b)
        na[7]=Q*(2*b-y)+t*Q*(z-b*x)
        J={6:h,8:-t*h,5:(3*b-y)*t*h,3:h*(y-4*b)+t*h*(-3*Q*b*x+2*Q*x*y-2*Q*z-V-4*b*j+j*y)/Q}
        aux=[j,Q,b,h]
    elif name=="K1":
        delta=Q*(x*y-z)+j*y-V
        na[10]=Q*(t*x-1)
        na[9]=t*Q*y
        na[7]=-Q*y+t*(Q*z+delta)
        J={8:h,6:r,5:h*y,3:y*r+h*(j*y-V)/Q+t*h*(Q*U*y-Q*V*x-Q*W+Q*j*x*y-V*j+j**2*y)/Q**2}
        aux=[j,Q,h,r]
    else:
        fixed=j
        aux=[j,Q,h,r]
        na[9]=-Q*t
        na[12]=0
        na[7]=2*Q-Q*x*t
        if name=="P1":
            na[7]-=j*y*t/w
            na[10]=-j*t/w
            J={5:h,3:r,8:t*h*3*j*(2*w-1)/(Q*(9*w-2)),
               6:-3*w*j*h/(10*Q)-t*(h*(398*Q**3*w+156*Q**3-690*Q*U*j*w-930*Q*U*j+883*Q*j**2*w*x+576*Q*j**2*x-639*V*j**2*w-258*V*j**2+432*j**3*w*y+379*j**3*y)+r*(1205*Q*j**2*w+510*Q*j**2))/(400*Q**2*j*(6*w+7))}
        else:
            J={3:r,5:h,6:t*h*Q*(w-1)/(j*(2*w-3))}
    return na, J, fixed, aux

def chart(name):
    na,J,fixed,aux=jet(name)
    def sq(a,i):
        return sum(a[k]*a[i-k] for k in range(max(0,i+1-len(a)),min(i+1,len(a))))
    ys=[sq(ma,i)-sq(na,i)+J.get(i,0) for i in low]
    vs=[ma[i] for i in ell]+nn+aux+[t]
    assert len(vs)==len(low)
    weights={ma[i]:16-i for i in range(15)}
    c={'L':9,'K0':10,'K1':10,'P1':8,'P2':8}[name]
    weights.update({u:c-i for i,u in enumerate(nn)})
    weights.update({Q:c-(7 if name[0]=='P' else c),j:c-8,b:2 if name=='L' else 3,h:2*c-{'L':3,'K0':6,'K1':8,'P1':5,'P2':5}[name],r:2*c-(6 if name=='K1' else 3),t:-3 if name=='L' else -2})
    return ys,vs,fixed,weights,c

def symbol(name):
    ys,vs,fixed,weights,c=chart(name)
    change={t:0,fixed:1}
    var=ma[:15]+[v for v in vs if v not in ma and v not in change]
    assert len(var)==25
    mat=[[g.diff(v).subs(change) for v in vs] for g in ys]
    shifts=[]
    for col in zip(*mat):
        wd=max(Poly(expr.as_numer_denom()[1],Q).degree() for expr in col)
        shifts.append(int(wd))
    mat=[[expand(f*Q**l) for f,l in zip(row,shifts)] for row in mat]
    D=sum(32-i for i in low)-sum([weights[v] for v in vs])+sum(shifts)-len([v for v in vs if v not in ma])*(32-2*c)
    return mat,var,[weights[v] for v in var],D,shifts

def line(ww,seed=0):
    rng=random.Random(seed)
    return [(rng.randint(2,500),rng.randint(2,500),w) for w in ww]

def values(curve,a,p):
    return [(x+y*pow(a,w,p))%p for x,y,w in curve]

def interp(ys,p):
    out=nmod_poly([],p)
    X=nmod_poly([0,1],p)
    basis=nmod_poly([1],p)
    for i,v in enumerate(ys):
        out+=basis*(int(v)-int(out(i)))*pow(int(basis(i)),-1,p)
        basis*=X-i
    return out

def prep(mat,var,wp,p):
    from sympy import lambdify,cancel
    def mod(v):
        v=cancel(v.subs(w,wp))
        up,dn=v.as_numer_denom()
        assert dn.is_Integer and dn%p, (up,dn)
        return up*pow(int(dn),-1,p)
    return lambdify(var,[[mod(v) for v in row] for row in mat],modules=[])
def curve_det(func,cu,D,p):
    return interp([nmod_mat(func(*values(cu,a,p)),p).det() for a in range(D+1)],p)
