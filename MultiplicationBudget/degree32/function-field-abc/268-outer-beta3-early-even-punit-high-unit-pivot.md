# 268. Fifth-order unit chart: the high pivot cannot fail at an odd place

In the active later-odd, early-even chart with p a unit and e>2/3, the preceding entries excluded all q,t poles and all bounded zero-q or zero-t residues. This entry keeps q,t units and assumes a finite place of odd residue degree. The coefficient field is the frozen generic field (a purely transcendental extension of the rational constants); a nonsplit quadratic over Q remains nonsplit there and in any extension of odd degree.

Normalize p=1 and the nonzero fifth-order frozen source Delta=1. Use the odd correction coordinates H,K,J,V of entries 264–267; let a,l,i denote the leading even coordinates. The high original equations solve for i,J,V successively, with pivots -2q,-2q,2. Hence (a,l) cannot both be zero, since H18 then forces i=0, incompatible with the nonzero even projective direction. Under the even-coordinate scaling, normalize a=1 if nonzero, otherwise a=0,l=1. This scaling is rational: scale (a,l,i) together and (H,K,J) inversely while keeping V and Delta fixed.

At the required weight, the frozen terms of H19, H23 and H15-Y3 H18/2 are, respectively, 2q-3/2, q and 4q^3-10q^2+10q-7/2+3t/2. The replay extracts these terms from the original circuit before elimination. Write z for the resulting H19 and w for the resulting shifted H15 plus 4(q-1)z. They are

    z = [a(80q^2-240q+96)-12l]H - 6(2a+l)K - q^2+3q-3/2,
    w = -(5/2)(q-1)(2q-1)(80aH-1)
        + t[24(((5q-1)a+l)H+aK)+3(1-q)/2].

If a=0,l=1, the determinant in (H,K) is 144t and is nonzero. For a=1, set Q=(q-1)(2q-1) and
S=3l^2+15lq-3l+40q^2-90q+42. The determinant is 48[tS-25(l+2)Q].

* When (l+2)Q is nonzero, determinant zero forces S nonzero and t=25(l+2)Q/S. At that value, the determinant formed by replacing the H column by the right-hand side is -45(l+2)^3 Q/S, which does not vanish. The singular system therefore has no solution.
* When (l+2)Q=0, determinant zero forces S=0 since t is a unit. If l=-2, S=20(2q^2-6q+3), with discriminant 12 for the primitive quadratic. If q=1, S=3l^2+12l-8, with discriminant 240. If q=1/2, S=3l^2+(9/2)l+7, with discriminant -255/4. Each requires a nonsplit quadratic, impossible at the stated odd place.

Thus the remaining odd high-e unit problem has a single, everywhere regular rational solution for the high corrections over (a,l,q,t,r) wherever the full system could have an odd solution. No alternate rank-loss chart is needed there. This result does not eliminate the regular double-unit locus: substitute the recovered corrections in the original low equations (and keep the high constraints and guards). Lower/critical e and other charts are not covered. No conclusion for global B-fibre parity or d(6).

## Additional exact regular subfaces

For a=1,l=-2, z and w pin (H,K,V)=(1/80,-1/40,-3/8), exactly the low-incompatible vector of 265. For a=0,l=1 and q=1 or q=1/2, z,w,H23 pin, respectively, (0,1/12,-1/2) and (-1/32,1/48,-11/32). In both cases the old even and original inhomogeneous low rows give the unit ideal over Q, even when i and J are left independent. Thus these three regular subfaces are excluded as well.
