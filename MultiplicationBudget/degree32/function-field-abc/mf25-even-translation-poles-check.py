from sympy import symbols,Poly,expand
X,c,t=symbols('X c t')
def mk(name,slots):
 return sum(symbols(name+str(i))*X**i for i in slots)
D=mk('D',list(range(11))+[12])
C=mk('C',list(range(1,7))+[8])+t
P=mk('P',list(range(11))+[12])-t*mk('Z',[0,1,2,4])
z=X**2+c
def parts(F):
 f,g=0,0
 for (i,),a in Poly(F,X).terms():
  if i%2:g+=a*z**(i//2)
  else:f+=a*z**(i//2)
 return f,g
(d,h),(a,k),(p,l)=map(parts,(D,C,P))
err=Poly(c*(h*k*p+h*l*a+k*l*d+X*h*k*l),X)
assert err.degree()<=24
assert max(i for (i,),v in err.terms() if i%2)<=21
assert max(i for (i,),v in err.terms() if v.has(t))<=16
assert max(i for (i,),v in err.terms() if i%2 and v.has(t))<=13
print('PASS exact translated high defects: degree 24, odd degree 21, t-dependent degree 16')
