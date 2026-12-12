"""The strict quartic case for horizontal C norm factors.
Use every target slot and keep the normalized octic constant independent.
"""
from flint import fmpq_mpoly_ctx
import sympy as sp
ctx=fmpq_mpoly_ctx.get(('A','B','D','U','V','c','T','Y','J','p4')+tuple('p'+str(i) for i in range(6,33)))
one=ctx.constant(1)
zero=ctx.constant(0)
A,B,D,U,V,c,T,Y,J,p4,*pp=ctx.gens()
chi=(5*A*B-A*Y-B*T)/2+J
C=[one,zero,A,B,D,chi,U*D,V*D,c*D**2]
y=[one,zero,T,Y,p4,3*J+T*Y/2,*pp]


def series(k,n):
    a=y.copy()
    for _ in range(k):
        for i in range(1,n+1):
            a[i]-=sum((C[j]*a[i-j] for j in range(1,min(i,8)+1)),zero)
    w=[one]
    for i in range(1,n+1):
        w.append((a[i]-sum((w[j]*w[i-j] for j in range(1,i)),zero))/2)
    return w


w=series(3,9)
assert not w[5]
t6,t5,t3=w[6],w[7],w[9]+A*w[7]+B*w[6]
R11=2*series(1,13)[13]
rem=y.copy()
for i in range(25):
    for j in range(1,9):
        rem[i+j]-=C[j]*rem[i]
i7,i6,i5,i3=[rem[32-j] for j in (7,6,5,3)]
q=[i7,i3-V*i6-U*i5,i5*t6-i6*t5,R11,t3-V*t6-U*t5]


def coef(pp,j,i):
    return ctx.from_dict({(*mm[:j],0,*mm[j+1:]):k for mm,k in pp.to_dict().items() if mm[j]==i})


def sub(pp,j,val):
    vv=list(ctx.gens())
    vv[j]=val
    return pp.compose(*vv)


def heads():
    assert [f.degrees()[2] for f in q]==[5,6,7,2,1]
    assert [f.degrees()[5] for f in q]==[2,3,3,0,0]
    for f in q:
        deg=f.degrees()[2]
        assert all(mm[0]<=1+2*(deg-mm[2]) for mm in f.monoms())
    for f in (i6,i5):
        assert f.degrees()[2]==6 and f.degrees()[5]<=3
        assert all(mm[0]+2*mm[2]<=13 for mm in f.monoms())
    for f in (t6,t5):
        assert f.degrees()[2]==1 and f.degrees()[5]<=0
        assert coef(f,2,1).degrees()[0]<=1 and coef(f,2,1).degrees()[1]<=1
        assert coef(f,2,0).degrees()[0]<=3 and coef(f,2,0).degrees()[1]<=2
    result=[coef(f,2,f.degrees()[2]) for f in q]
    assert result[4]==3*(chi-A*V-B*U+2*U*V)/2
    rest=coef(q[4],2,0)
    assert rest.degrees()[0]==3 and rest.degrees()[1]==3
    assert coef(rest,1,3)==-5*one/16
    assert coef(rest,0,3)==5*(-19*B+7*V+4*Y)/16
    v0=(5*B-Y)/2
    assert sub(coef(rest,0,3),4,v0)==5*(Y-3*B)/32
    assert sub(coef(result[0],0,1),4,v0)==4*(Y-4*B)*(5*c-3)
    assert sub(coef(result[1],0,1),4,v0)==c*(Y-4*B)*(3*c**2-5)
    print("All degree bounds, cubic coefficients and escaping A and B heads verified.")
    return result

def compact(rows):
    center=-(5*A*B-A*Y-B*T)/2+A*V+B*U-2*U*V
    H=T*Y/4-2*J
    h=5*(T-4*A)*(Y-4*B)/8-H/2
    args=list(ctx.gens())
    args[0],args[1],args[3],args[4]=A+T/4,B+Y/4,U+T/8,V+Y/8
    rr=[sub(f,8,center).compose(*args) for f in [*rows,H,h]]
    m,n,r=A*B,A*V+B*U,U*V
    assert rr[0]==-((75*c**2-180*c+69)*m+(-30*c**2+136*c-66)*n+(12*c**2-80*c+52)*r)/2
    assert rr[1]==-c*((9*c**2-75*c+45)*m+(6*c**2+30*c-34)*n+(4*c**2-12*c+20)*r)/2
    assert rr[2]==6*(c-2)*(c**2+2*c-1)*(A*V-B*U)
    assert rr[3]==3*(5*m-6*n+4*r)/4
    assert not rr[4] and rr[5]==5*m-2*n+4*r and rr[6]==(15*m+2*n-4*r)/2
    print("Centered constant heads verified as linear forms on three products.")


def eliminate():
    x=sp.Symbol('x')
    e=sp.Matrix([75*x**2-180*x+69,-30*x**2+136*x-66,12*x**2-80*x+52])
    f=sp.Matrix([x*(9*x**2-75*x+45),x*(6*x**2+30*x-34),x*(4*x**2-12*x+20)])
    g=(x-2)*(x**2+2*x-1)
    for row in ([15,2,-4],[5,-6,4]):
        w=sp.Matrix(row)
        d=sp.Poly(e.cross(f).dot(w),x,domain=sp.QQ)
        i,j,k=e.cross(w)
        assert d.degree()==5 and sp.gcd(d,sp.Poly(g,x)).degree()==0
        assert sp.gcd(d,sp.Poly(j**2-4*i*k,x)).degree()==0
    print("Two degree-five determinants, four exact unit gcds including degree at infinity.")


if __name__=="__main__":
    compact(heads())
    eliminate()
    from c_wall_duals import normal
    assert [normal(j)[3] for j in [1,2,4]]==[1,42,15]
    print('All three known walls are horizontal.')
