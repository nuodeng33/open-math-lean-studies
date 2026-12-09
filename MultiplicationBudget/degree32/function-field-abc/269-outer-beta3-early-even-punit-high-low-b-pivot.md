# 269. Original low b pivots and the high e double-unit resonances

Continue 268, with p=1, e>2/3, q,t units, Delta normalized nonzero and a finite place of odd residue degree. Here b is the constant term of the even divisor d12; it is not the fixed chart index beta. The even residual coordinates are normalized to a=1 or a=0,l=1.

The original even residues e6,e10 (see 259) are affine in b. Write A6,A10 for their b coefficients. The two even equations force at least one of these coefficients to be nonzero. On a=0,l=1 simultaneous zero gives i=3 and r=-1, where e10=10. On a=1 simultaneous zero gives i=3r-6+3l and 3(r+1)l=14-6r, forcing r!=-1. On substituting, the constant terms of e6,e10 have numerators proportional to
    6r^4-21r^3+21r^2-11r+1,   15r^2-24r+11,
which are coprime. The replay also checks the four-equation unit ideal directly over Q in both charts. This provides a regular two-chart elimination of b, not a claim that every remaining original residue is excluded.

On a=1 with A10=0, solve i=3r-6+3l. Then e10=0 gives
    (-3r^2-6r+7)l=6r^2-28r+18.
The coefficient is the nonsplit intrinsic quadratic already checked in 260. Thus l,i are rational in r. Since A6 does not vanish on this locus, e6 gives b as a rational function of r. The previously excluded l=-2 face and the high determinant nonvanishing are retained, so these rational substitutions lose no candidate. At q=1 or q=1/2, the high rows recover H,K,J,V after H18 solves t (coefficient 3(l+2)). The four inhomogeneous low equations reduce to one-variable numerators in r. Their exact rational gcd is one for both q values. Thus both resonances are excluded on A10=0.

On a=1, A10 nonzero, q=1, use e10=0 to solve b and substitute in e6 and the four inhomogeneous low rows. After the high recovery, the five resulting numerator polynomials have total degrees 5,5,6,4,5. Their ideal saturated by A10(3l^2+12l-8)(l+2) is the unit ideal over Q, checked with a ring of three free variables i,l,r and one saturation variable. These guards are all proved nonzero on the chart. The test uses necessary conditions of the original circuit, so a char-zero unit ideal suffices, without any sufficiency assumption or specialization argument. Combined with the prior a=0 exclusion and the zero pivot case, all q=1 residues in the high e double-unit chart are impossible.

This does not exclude q=1/2 everywhere (its A10 nonzero face is not covered here), other double units, the critical/lower e regions, or globally settle B-fibre parity and d(6).
