"""Independent coefficient tests for the two degree-ten A limits."""
import sympy as s
t,d,p,q,j,b,r,k,u,v,w=s.symbols('t d p q j b r k u v w')
alpha=q-b
f=t*alpha
h=t*(j-alpha*p)+d*(2*alpha-q)
a=p-d/t
g=k-a*d/t-r/t
n=u+a*r+b*f+g*d
m=v+a*h+b*r+g*f
l=w+b*u+a*v+g*h
Za=d/t-a;Zb=alpha-b
E=l-Zb*n-Za*m
P8=2*n*m;P6=Za*P8+n*E;P5=Zb*P8+m*E
P3=h/t*P8-b*P6-a*P5+E*l
P0=[P8,P6,P5,P3]
def coef(f,i):return s.expand(f).coeff(t,i)

def chart():
    assert not any(s.expand(t**k*y).as_numer_denom()[1].has(t)
                   for y,k in zip([n,m,E,*P0],[2,1,2,3,4,3,4]))
    assert coef(n,-2)==d**3 and coef(m,-1)==b*d**2
    assert coef(E,-2)==-2*b*d**3
    assert [s.factor(coef(h0,i0)) for h0,i0 in zip(P0,[-3,-4,-3,-4])]==[
        2*b*d**5,2*b*d**6,2*b*d**5*(-3*b+q),2*b*d**6*(-4*b+q)]
    L=s.Symbol('L')
    J=v-d*j+d*p*q-q*r
    def jet(y,k):return s.factor(coef(y.subs(b,t*L),k))
    assert s.expand(jet(P6,-3)-d**4*(2*d**2*L+J))==0
    assert s.expand(jet(m,0)-(d**2*L+J))==0
    assert s.expand(jet(E,-1)+2*d**3*L+3*d*J)==0
    # chi=(q-3b+E/n)*A + j-alpha*p-d*E/(2*n*t)
    assert not s.expand(P3-(q-3*b)*P6-(j-alpha*p)*P8-E*(Za*2*m+E)+d*m*E/t)
    print("The bounded N10 chart, both slopes and the second-order b center verified.")


T1,T2,T3,beta=s.symbols('T1 T2 T3 beta')
J=v-d*j+d*p*q-q*r
phi=(v-q*r)/d
kap=(q*u-w+r*phi)/d**2
def actual(g):
 return g.subs({u:u-t*T1,v:v-t*T2,w:w-t*T3+t*(b*T1+a*T2)},simultaneous=True)
def highp(g):
 m0=s.Poly(s.expand(actual(g)*t**4),b,t)
 z=0
 for (ii,jj),cf in m0.terms():
  if ii+jj<=3:z+=cf*t**(ii+jj)*(-J/(2*d**2)+beta*t)**ii
 return s.Poly(z,t)
def special():
 d8,d6,d5,d3=[highp(g) for g in P0]
 for g in [d8,d6,d5,d3]:assert not g.nth(0) and not g.nth(1)
 assert s.expand(d8.nth(2)-d**3*J)==0
 assert d6.nth(2).diff(beta)==2*d**6
 assert not (d5-q*d8).nth(2) and not (d5-q*d8).nth(3)
 assert s.expand((d3-q*d6-d8*phi).nth(2))==0
 assert s.expand((d3-q*d6-d8*phi).nth(3)-d**3*J*kap)==0
 print("Exceptional chart: the normal derivative is independent of the free sixth coefficient.")

x=s.Symbol("X")
def trial():
 def poly(expr):return s.Poly(expr,x,domain=s.QQ)
 S=poly(x**16+x**14-5*x**13+2*x**12-4*x**11-2*x**10+x**9+5*x**8+2*x**7+2*x**6+2*x**5-4*x**4-x**3-4*x**2+4*x-3)
 W=poly(x**10+4*x**8-5*x**7-5*x**6+2*x**5-4*x**4+4*x**3-2*x**2-x+2)
 d,r,q,z=W.nth(10),W.nth(8),S.nth(13),s.Integer(-5)
 assert W.nth(5)-q*r+d*(S.nth(14)*q-S.nth(11))==21
 M=S+(W**2).div(S)[0]*s.Rational(1,2)
 phi=(W.nth(5)-q*r)/d
 K=(q*W.nth(6)-W.nth(3)+r*phi)/d**2
 D=[poly(x**j) for j in range(7)]+[poly(x**8),poly(x**10+q*x**7),poly(x**12+q*x**9+phi*x**7)]
 cols=[]
 for i,V in enumerate(D):
  off=(V.nth(5)-q*V.nth(8)-phi*V.nth(10))/d
  if i==9:off+=K
  col=2*M*(W*V).div(S)[0]-2*W*V+poly(z*off*x**3)
  cols.append(col)
 cols.extend([poly(x**8+q*x**5+phi*x**3),poly(x**6+q*x**3)])
 mat=s.Matrix([[g.nth(i) for g in cols] for i in [3]+list(range(5,16))])
 assert mat.det()==14988231910912
 assert mat[1:,[*range(9),10,11]].det()==-57704620800
 print("Full differential and boundary differential verified over Q.")


if __name__=="__main__":
    chart()
    special()
    trial()
