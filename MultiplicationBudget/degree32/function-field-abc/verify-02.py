from sympy import symbols, Rational as Q, expand
K,L,U,V,u,h,q,s,n,W,sg = symbols("K L U V u h q s n W sigma")
M = K*L
rel1 = h*q*q + 2*W + Q(2,3)*U*V - n*s - Q(3,4)*h*s*s
rel2 = 2*sg + u + K*V + L*U
b = u*u + 12*M*W - 6*M*n*s - Q(9,2)*M*h*s*s
target = (K*V-L*U)**2 - (4*sg*sg+4*u*sg+6*h*M*q*q+b)
assert expand(target - ((K*V+L*U-2*sg-u)*rel2-6*M*rel1)) == 0
print("Exact identity in the rational polynomial ring verified.")
assert expand(b.subs(u,n+Q(3,2)*h*s)-
 (n*n+12*M*W+3*(h-2*M)*n*s+Q(9,4)*h*(h-2*M)*s*s)) == 0
print("s-pole leading square-class coefficient identity verified.")
