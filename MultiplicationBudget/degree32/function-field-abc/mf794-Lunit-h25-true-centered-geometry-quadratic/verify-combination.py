from sympy import symbols, expand
A,F,G,D,U,B,Z,j,P=symbols("A F G D U B Z delta PP")
M=600*A*D+9*A*U-240*D*F-10*F*U+8*G
l9=B*M/16
l7=-(8*A+8*D*Z-4*F-U*Z)*l9/4
assert expand((l7-U*Z*l9/5+(2*A-F+2*j*Z)*l9).subs(D,U/40+j))==0
assert expand((-B*P**2*(F*U-2*G)/2+(2*A-F)*3*B*P**2*U/2)
    .subs(A,(2*F*U-G)/(3*U)))==0
print("MF794_CORRECTED_LOW_COMBINATION_CANCELS_LAMBDA_AND_GEOMETRY2")
