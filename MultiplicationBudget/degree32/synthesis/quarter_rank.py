"""Codimension of the second reflection pencil's normal kernel."""
from sympy import Poly,Matrix,symbols,expand
Z,c,k,p,r,t,a,u,v,b,d,g=symbols("Z c k p r t a u v b d g")
C=Z**2+c*Z+k; D=Z**3+p*Z**2+r*Z+t
U=u*Z+v; V=b*Z+d
Q=C*(D+a*C+U)+V
P=D+2*a*C+U
bc=P*D+g;bd=Q+C*D
m,n,f,j,Ue,Ve,Re,x,y,i,l,o,s,h,w=symbols("m n f j Ue Ve Re x y i l o s h w")
dv=symbols('dv')
dc=-2*m*Z+j;dd=m*Z**2+n*Z+f
ce=x*Z+y;de=i*Z**2+l*Z+o
sigma=x*m-2*m*i+4*x*m
mix=bc*h+bd*((h+sigma)*Z+w)+D*(2*a*ce*dc+ce*(dd+Ue)+dc*(de+s))+dd*(P*ce+C*(de+s)+dv)+de*(P*dc+C*(dd+Ue)+Ve)
M=Poly(bc*dc+bd*dd+C*D*Ue+D*Ve+Re,Z)
H=Poly(mix,Z)
def solvehead(sub):
    sub=sub.copy()
    for T,index,X in [(M,6,j),(M,5,Ue),(M,3,Ve),(H,6,h),(H,5,w)]:
        poly=expand(T.nth(index).xreplace(sub));d=poly.diff(X);assert d.is_number and d
        sub[X]=expand(X-poly/d)
    return [expand(T.nth(index).xreplace(sub)) for T,indices in [(M,(4,2,1)),(H,(4,3,2,1,0))] for index in indices],sub

def rank_test():
    assert M.nth(7)==0 and M.nth(0).diff(Re)==1
    # Nonzero highest direction.
    rows,aux=solvehead({m:1})
    sub={}
    for row,var,k0 in zip(rows[:3],[v,d,g],[-1,1,-2]):
        row=expand(row.xreplace(sub))
        assert row.diff(var)==k0
        sub[var]=expand(var-row/k0)
    assert not sub[v].has(d,g) and not sub[d].has(g)
    Y=[expand(q.xreplace(sub)) for q in rows[3:]]
    assert Y[0].diff(s)==-1 and not Y[0].has(dv)
    V0=expand(s+Y[0])
    Y2=expand(Y[2].subs(s,V0))
    assert Y2.diff(dv)==1
    V1=expand(dv-Y2)
    red=[expand(Y[i].subs(s,V0).subs(dv,V1)) for i in [1,3,4]]
    vs=Matrix([o,y,l,x,i])
    arr=Matrix(red).jacobian(vs)
    assert (arr*vs-Matrix(red)).applyfunc(expand)==Matrix.zeros(3,1)
    assert arr[0,0]==-4*a and arr[1,0].diff(t)==4 and not arr[1,0].has(b)
    assert arr[2,0].diff(b)==-1
    T0=arr.subs({c:0,k:0,p:0,r:0,t:a**3,u:0,n:0,f:0})
    assert expand(T0[:2,[0,2]].det())==-28*a**5
    assert expand(T0[1:,[0,1]].det())==-32*a**8-b**2
    T1=arr.subs({a:1,b:2,c:3,k:4,p:5,r:6,t:7,u:8,n:9,f:10})[:,0:3]
    assert T1==Matrix([[-4,-16,24],[150,552,-862],[182,345,-788]]) and T1.det()==152
    print("First direction: all three ranks bounded by integer minors and a homogeneous slice.")

    # Middle direction: three base pivots and four restrictions.
    rows,_=solvehead({m:0,n:1})
    sub={}
    for row,var,k0 in zip(rows[:3],[u,b,d],[-1,1,1]):
        row=expand(row.xreplace(sub))
        assert row.diff(var)==k0
        sub[var]=expand(var-row/k0)
    assert not sub[u].has(b,d) and not sub[b].has(d)
    H4,H3,H2,H1,H0=[expand(q.xreplace(sub)) for q in rows[3:]]
    assert H4.diff(y)==2 and not H4.has(s,o,dv)
    assert H3.diff(s)==-1 and H3.diff(o)==-2 and not H3.has(dv)
    assert expand(H2.diff(o)-2*H2.diff(s))==-a+2*p-2*c-2*f
    assert not H2.has(dv) and H1.diff(dv)==1

    # Constant direction. a=0 in the base rows, so the z^3 pivot drops.
    rows,_=solvehead({m:0,n:0,f:1})
    assert rows[0]==a and rows[1].diff(v)==1 and not rows[1].has(b)
    assert rows[2].diff(b)==1
    H4,H3,H2,H1,H0=[expand(q.subs(a,0)) for q in rows[3:]]
    assert H4==H3==0 and H2.diff(s)==1 and not H2.has(l,dv)
    assert H1.diff(l)==-u and not H1.has(dv) and H0.diff(dv)==1
    print("Middle and constant directions: all pivots and zero-pivot alternatives checked.")


if __name__=="__main__":
    rank_test()
