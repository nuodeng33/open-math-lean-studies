# 136. Further q-small b-corner rate screens

Let k=v(J)/m in (0,1), t=1−k, a=v(r−2/3)/m>0,
y=v(q)/m−1>0. Write X,Y,Z for the unit parts of J,bq,r−2/3.
In the exact support of 135 the minimal row18 weight, plus 4,
is min(min(2a,y)−2t,a−t,0).

If a<t then y=2a. The a<1/2 region was ruled out in 135;
for a>1/2 the -5+2k+a monomial in row19 is unique minimum.
For a=1/2<t the exact face gives 10Y−9Z²=0 and
270Y+243Z²=25, incompatible with 378Y+243Z²=20.

If a>t then y=2t. For t>=1/2 the row19 monomial of weight
-4+k is uniquely minimal. For t<1/2 the minimal row18 and
row15 forms force 160X²Y+1=0 and 480X²Y−1=0, incompatible.
These inequalities can all be checked directly on the
restricted support of 135; k>0 is used to discard
higher J powers in the zero-rates group.

Thus for 0<k<1 we must have a=t and y>=2t. If t!=1/2
and y>2t, the non-tied y terms drop. For t<1/2 the
row19 and row18 conditions in A=XZ differ by 60A,
impossible. For t>1/2 row19 forces A=1/24, but row18
has form 144A²+48A−1, nonzero there.

If a=t,y=2t,t<1/2, set B=X²Y. Sum and difference of
rows19 and18 force B=3A/16 and 144A²+18A−1=0. Row15
does not remove either root A=1/24,-1/6. At A=-1/6
the initial s0 is nonzero and the weight bound for tau
is nonnegative, so there is no pole. The root 1/24
has B=1/128 and cancellation in s0. For t>1/2 at
the same y equality row19 forces A=1/24 and row18
again gives B=1/128. Both ranges thus give a common
next chart with original rational scaled functions
A=bJ(r−2/3), B=b³J²q, and variables u=J, v=1/(bJ).
The exceptional rate t=1/2 and the unit-J endpoint
k=0 still need their own analyses. None of the
remaining branches is claimed to lift.

Finish the equal-rate point t=1/2. The corresponding
s0 weight comparison has nonnegative naive tau valuation;
so a pole forces 160B−144A²−1=0 in the tied case and
−144A²−1=0 when y>1. Combining with high18 forces
A=1/24 in either case, and then B=1/128 if y=1,
whereas y>1 is inconsistent. At the common resonant
A=1/24,B=1/128, substitute b=1/(uv), r=2/3+A v,
J=u, q=B u v³. Normalize each polynomial by common
monomials. Exact elimination of B using the unit s0
pivot places the three high rows in the ideal (s0,T)
for the normalized old guard T. Normalized high19/15
are in (u,v). Divide them by the smaller-order member
of u,v on the appropriate blowup chart; their ideal
membership persists, since T has no common factor with
that exceptional coordinate (its constant form is 24A−1).
The resultant coefficient of B elimination remains a unit.
Together with high18, the normal A,B minors of the divided
equations are nonzero at both strict u/v endpoints;
at equal orders the two possible exceptional ratios u/v
are 27/160 and 189/320, hence cannot both hold.
This forces s0 to be identically zero on all such charts,
excluding genuine lifts. This completes the positive-k range.

At k=0, the same first weights exclude a<1 (the same
strict/equality comparisons, or unique term for 1/2<a<1).
For a>=1 the row18 minimum rules out y<2.
Thus use h=1/b, unit J, R=(r−2/3)/h,
and Q=q/h³ integral. This time leading high19 solves R
and leading s0 solves Q with nonzero pivots proportional
to J² and J⁶. Exact leading high and C0 evaluations vanish
on that recovered graph. The full normalized high rows
again belong to (normalized s0,C0) after exact unit Q
elimination; the common normal rank-loss gcd is a power
of J (J^25), which is a unit. This excludes the whole k=0
endpoint. In the same comparisons q identically zero
means simply omit q-positive terms; this is the y-infinite
case already covered in the excluded or endpoint charts.

Consequently the entire b-only rectangle k<1,l>1 is even
or excluded (in fact no poles in the strict non-guard case).
The other b-only rectangle k>1,0<=l<1 (J small), at residue
r=2/3, is not covered. This is still short of simultaneous
poles and global parity. Exact algebra, not Lean.
