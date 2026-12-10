import sympy as S
R=S.Rational
a,c,b,s,m,k,q=S.symbols('a c b s m k q',real=True)
P=(a-1)**2/3+(a-1)*b+b*b
Phi=P-(a-1)*c/2-b*c+c*c/3-(a+1)*(c-b)**4/(12*a*a*c)
xi=(1-a)/2
g=Phi.subs(b,0)-R(7,12)*(1-a)**2
j=(1-a)**2/4+S.diff(Phi,b).subs(b,0)*xi
# R = R0+q R1+q² R2; after profiling xi, correction -R1_xi²/4
# R1 = -(xi²+(a-1)xi)+Phi_b xi; at xi0 first term derivative vanishes.
l=S.diff(Phi,b,2).subs(b,0)*xi*xi/2+xi**3/(3*c)-S.diff(Phi,b).subs(b,0)**2/4
# pair expansion through m^4 via formal series in a,c around a=c=s/2
# a +/- = s(1±m)/2, c=s/2(1-m²/2-m⁴/8...)
def coeffs(F,deg=4):
    out=[]
    for n in range(0,deg+1,2):
        ans=0
        for i in range(0,n+1,2):
            for h in range((n-i)//2+1):
                pol=S.Poly((-s*m*m/4-s*m**4/16)**h,m)
                z=pol.nth(n-i)
                if not z: continue
                ans+=2*S.diff(F,a,i,c,h).subs({a:s/2,c:s/2})*(s/2)**i*z/S.factorial(i)/S.factorial(h)
        out.append(S.factor(ans))
    return out
F0,F2,F4=coeffs(g);F0-=k*s*s/6;F2+=k*s*s/6
J0,J2=coeffs(j,2);L0,L2=coeffs(l,2)
print('F0',S.factor(F0),'F2',S.factor(F2),'F4',F4)
print('J0',J0,'J2',J2,'L0',L0,'L2',L2)
# after scale profiling P=F0 + q[J-3/4 Fs²] + q²[L -3/2 Fs Js+9/8 Fs² Fss]
Fs0=S.diff(F0,s);Fs2=S.diff(F2,s);Fss0=S.diff(Fs0,s);Fss2=S.diff(Fs2,s)
V2=S.factor(J2-R(3,2)*Fs0*Fs2)
W2=S.factor(L2-R(3,2)*(Fs0*S.diff(J2,s)+Fs2*S.diff(J0,s))+R(9,8)*(Fs0**2*Fss2+2*Fs0*Fs2*Fss0))
kap=R(25,8);zet=-R(423,64)
C1=V2.subs({s:1,k:kap});C2=S.factor(W2.subs({s:1,k:kap})+zet*S.diff(V2,k).subs({s:1,k:kap}))
quart=F4.subs(s,1)
print('V2',S.factor(V2.subs(s,1)),'W2',S.factor(W2.subs(s,1)))
print('C1',C1,'C2',C2,'quart',quart,'chi_star=',S.factor(6*(-quart/4-C2)))
assert S.factor(F0+(2*k*s**2+3*s**2-11*s+6)/12)==0
assert S.factor(F2-s*(8*k*s-7*s-18)/48)==0
assert S.factor(F4-s*(7*s-26)/192)==0
assert S.factor(V2.subs(s,1)-(4*k*k-13*k+28)/24)==0
assert S.factor(W2.subs(s,1)-(1152*k**3-2640*k*k-1152*k-1517)/9216)==0
assert C1==R(141,128) and C2==-R(13099,4608) and quart==-R(19,192)
chi=S.symbols('chi',real=True)
A=C2+chi/6; chi_star=R(13213,768)
assert S.simplify((A/4+quart/16).subs(chi,chi_star))==0
assert S.simplify(S.diff(A/4+quart/16,chi)-R(1,24))==0
y=S.sqrt(-quart/2)
assert S.simplify(((A+quart/2)+y*y/2).subs(chi,chi_star))==0
assert S.simplify(((A+quart/2)*y+y**3/6).subs(chi,chi_star)+y**3/3)==0
assert S.simplify(8*y**3-19*S.sqrt(114)/2304)==0
# Check exact clipping tail continuation and balance expansions independently.
z=S.symbols('z',real=True)
phi=lambda a,z:(a-1)**2/3+(a-1)*z+z*z+(a+1)*z**3/(3*a*a)
assert S.factor(R(1,3)-phi(a,-a-z)-z*z/a-(a+1)*z**3/(3*a*a))==0
print('UPPER WINDOW exact coefficient and inner branch checks PASS')
