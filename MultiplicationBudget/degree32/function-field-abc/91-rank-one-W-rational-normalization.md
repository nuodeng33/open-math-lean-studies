# 91. Rational normalization of the first-odd rank-one curve

On p=1 write the exact W determinant as A(r)b²+B(r)b+C(r), where
A=12(3r²−9r+8), B=−120r³+360r²−336r+80, and
C=3r⁵+96r⁴−286r³+292r²−117r+16. Its discriminant is exactly
  B²−4AC = 16 (1−3r) (3r³−6r²+9r−4)².
Indeed the coefficients in ascending order are
256,−1920,5520,−8304,7776,−4896,1872,−432.
Thus its two-sheeted presentation is actually a rational curve:
  z = (2Ab+B)/[-4(3r³−6r²+9r−4)],
  r = (1−z²)/3,
  b = (z⁵−11z⁴+10z³−26z²+4z−2)/(18(z²−z+4)).
This follows by substitution in b=(-B-4z f3)/(2A);
the factor z²+z+4 cancels. On the stated open set the maps are
inverse and come from the original r,b residue field.

A=0 has even r-degree support; f3=0 is already handled at active
feedback in the bounded cubic check. The ordinary normalization
has genus zero and z determines the square class in the original
residue field. In particular for an odd-degree residue extension
of Q(r), a nonsquare 1−3r is an obstruction; if z=0 the argument
does not exclude the ramified point. This helps treat r-dependent
candidate components, but does not itself settle their τ pole
parity. Rather than norm quadratic b repeatedly, substitute this
normalization into the reduced r,b,free-odd,q equations and track
z=∞ and the guards separately.
