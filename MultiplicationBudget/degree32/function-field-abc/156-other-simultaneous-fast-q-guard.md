# 156. Close cells 13 and 14 with a shared low guard graph

Both saturated residue reductions force r=2/3, with b and q
poles and k=bJ of positive order. Put h=1/b, with h positive.
For 13 q/b is a pole; use u=b/q positive, so q=1/(hu).
For 14 q/b is a unit; use u=q/b, so q=u/h. In each chart
J=kh. Normalize after stripping the exact common Laurent
monomials. The two high rows H19,H18 and the two low guard
rows S,T both vanish at r=2/3,h=0,k=0. Their Jacobians in
(r,h) are nonzero constants in 13 and nonzero constants
times u^6 and u respectively in 14, checked identically
in the residual unit u. Thus formal graphs are available
for both pairs: over QQ[[u,k]] in 13 and QQ[u,u^-1][[k]]
in 14.

For the normalized original q slope A, exact coefficient
identities give S=A+u B in 13 and S=u A+B in 14. Common
B is h² times a polynomial with a nonzero center value (primitive factor -1600),
thus a unit in the formal or localized coefficient ring.
The guard graph cannot have h identically zero: the
h=0 specializations of S,T have exact gcd 1 in QQ[r,k,u],
and hence are relatively prime in r over QQ(k,u).
Consequently A on the guard graph is nonzero as a formal
function in both charts. The original cleared identities
force the high equations on that formal graph. The unit
high determinant identifies it with the unique high graph.
The exact formal identity S=0 can then be evaluated at
each actual place, including at any unit u in 14, where
the coefficient ring used only powers of u as denominators.
That contradicts s0 nonzero on each genuine branch.
No counting argument uses extension of the residue field.

Other pair descriptions 11,12,22 still need work.
