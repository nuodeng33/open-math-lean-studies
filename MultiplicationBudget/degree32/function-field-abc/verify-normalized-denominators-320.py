from sympy import symbols, Rational, cancel
A,D,L,S,Nh,Nk,qnum,qden,tnum,tden=symbols('A D L S Nh Nk qnum qden tnum tden')
q=qnum/qden; t=tnum/tden; l=L/A; h=Nh/D; k=Nk/D;s=S/D
Q=Rational
z=s*q*(3-q)+(96-12*l)*h-6*(2+l)*k-Q(3,2)
w=Q(5,2)*s*(q-1)*(2*q-1)+t*(24*((l-1)*h+k)+Q(3,2)-Q(3,2)*s*q)
Zn=S*A*qnum*(3*qden-qnum)+((96*A-12*L)*Nh-6*(2*A+L)*Nk-Q(3,2)*A*D)*qden**2
Wn=Q(5,2)*A*S*(qnum-qden)*(2*qnum-qden)*tden+tnum*qden*(24*((L-A)*Nh+A*Nk)*qden+Q(3,2)*A*(D*qden-S*qnum))
assert cancel(z*A*D*qden**2-Zn)==0
assert cancel(w*A*D*qden**2*tden-Wn)==0
print('320 identities exact: Zn=(A D qden^2) z; Wn=(A D qden^2 tden) w')
