# Exact winding levels on the logarithmic ends of the real marked curve

Use [REAL-MARK-WINDING](REAL-MARK-WINDING.md) and the notation of
[LOG-MARK-44](LOG-MARK-44.md) and [LOG-PAIR-44](LOG-PAIR-44.md). Fix a general real target, including its lower rows.
Write $\sigma=\operatorname{sgn}h$, $k=(U,D)$, $q=(i,j)$,
$q_3=Di+Uj$, $p=(x,y)$, $b=(B_1,B_2)$, and
$w_*=q-q_3k/h$. Use $\lambda=\ell+a_0$ as the trial position
at the limiting foot. A translation of the position coordinate
is harmless to all degrees. The positive factors $1+\lambda^2$
in REAL-MARK-WINDING can be replaced by any continuously varying
strictly positive quadratic with positive leading coefficient,
by a convex homotopy and the same rank tests.

Fix one real finite limiting mark of LOG-MARK-44. Denote by
$I^-,I^+$ the two neighboring integer levels of (5) there, in
either order. Write $\mathfrak l$ for the normalized plane in
LOG-PAIR-44 (2), evaluated at this foot. On its end where the
actual quadratic $p_{\rm sq}$ is strictly positive throughout the
position line, the degree of the end fiber map (2) of
REAL-MARK-WINDING, with the position oriented by increasing
$\lambda$, is
$$
 \boxed{\displaystyle
 d_+=-\sigma\left(I^-+I^+
          +\operatorname{sgn}(a_0\det(k,q)\mathfrak l)\right).}      \tag{1}
$$
This is the **projective** degree, one of $-4,-2,0,2,4$.
In particular two such ends on a common marking arc where the
quadratic remains positive, with different displayed levels,
force at least $|d_+-d'_+|/2$ actual seven-product solutions.
This assertion permits intermediate infinite first markings.
The general arc theorem also permits nonpositive minima, at the
cost of the extra $p_{\rm sq}=0$ boundary term.

## 1. The limiting unmarked degree

At a logarithmic foot the six entries of the square test in
REAL-MARK-WINDING are
$$
 \begin{aligned}
 p_{\rm sq}&=\lambda^2,\qquad w=-2\lambda p-4q,\\
 (c,d)&=-4b-4\lambda q,\qquad e=2xy-4B_3-4\lambda q_3 .
 \end{aligned}                                                      \tag{2}
$$
For instance the input difference in LOG-MARK-44 (3) has coordinates
$(-\lambda,a,x+2i/\lambda,y+2j/\lambda)$. The first three square
rows give those above and the remaining three residuals against
that difference are $-4$ times (3). These identities hold as
polynomial identities in the trial position.

Let the two entries of the boundary pair before dividing out the
first mark be denoted $(F_1,F_2)$, including the positive quadratic
in the first entry. In (2), $X$ has degree at most four and
$Y_*+(1+\lambda^2)R_1$ has degree at most six. In fact
$$
 \begin{aligned}
 J&=\tfrac4h\{(B_3+\lambda q_3)\lambda^2
                  +(xj+yi)\lambda+2ij\},\\
 B_*&=-4\lambda^2(b+\lambda q)+kJ,\\
 [\lambda^6]F_2&=16\big(\|w_*\|^2+\det(k,q)^2\big).
 \end{aligned}
$$
The last assertion uses $[\lambda^4]R_1=16\det(k,q)^2$.
Thus the degree-seven pair has a virtual zero at infinity.
After removing this factor, let $D_{\rm lim}$ be the degree of
the projective pair of degree six at an unmarked general foot.
Then
$$
                        D_{\rm lim}=-2\sigma I.                     \tag{3}
$$

To justify this globally, allow the following ten quantities
$U,D,h,x,y,i,j,B_1,B_2,B_3$ to vary independently
with $h$ of either fixed sign, as in LOG-MARK-44 §2. We may
join general points by paths avoiding all loci of real codimension
at least two. The jump argument there for $I$ applies on this
independent parameter space. For the projective degree the only
codimension-one events are the actual finite markings at nonzero
$\lambda$. Indeed $q=0$ is codimension two. At $\lambda=0$ the
first square row is identically zero, but the remaining entries
in (2) have free $q,b,B_3$. The exceptions in (3) of
REAL-MARK-WINDING therefore require at least two conditions
after dropping that already fixed row. At infinity simultaneous
vanishing requires $w_*=0$ and $\det(k,q)=0$, forcing $q=0$
or $q$ proportional to $k$ with $2UD=h$. At a finite nonzero
trial position the exception $w=0,B_*=0$ requires four
conditions before the trial variable. All these exclusions are
of codimension at least two. Away from them the square test is
exact. The simple, separate crossings of LOG-MARK-44 §2 are
therefore sufficient for comparing the two degree jumps.

At one crossing parameterize the path transversely by $s$. Write
$$
 V=b+ap/2-a^2k/4+(\lambda+a/\lambda)q,\qquad
 K=B_3+\lambda q_3+(xj+yi)/\lambda+2ij/\lambda^2-a^2h/4 .
$$
The determinant of $(V_\lambda,V_a)$ equals
$(1-a/\lambda^2)d_*'(a)$ in the notation of LOG-MARK-44.
The jump of $I$ is
$\operatorname{sgn}((\lambda-\lambda')d_*'(a)\dot K)$,
where $\lambda'$ is the other root in the same quadratic
and $\dot K$ is the derivative along the solution of $V=0$.
In the elimination of REAL-MARK-WINDING §4 use the signed
first coordinate $A=-\lambda$, and $B=a$ as the trial
difference's quartic coefficient. The three raw lower square
residuals are $-4(V,K)$. The dot-product row now has derivative
$\lambda\|w\|^2$ in $a$. The two remaining rows agree in
orientation with $(F_1,F_2)$ up to the sign of $h$. Hence
$$
 \operatorname{sgn}\det D_{s,\lambda}(F_1,F_2)
  =-\operatorname{sgn}(\lambda h)
                 \operatorname{sgn}\det D_{s,\lambda,a}(V,K)
  =-\sigma\,\Delta I .
$$
The projective degree jump is twice this sign, by the local disk
argument of REAL-MARK-WINDING.

To fix the additive constant take $p=0$, $b=b_0 k$, $b_0<0$,
with $ij\det(k,q)\ne0$. Then $d_*$ has no real root, so $I=0$.
At every real finite zero of $X$ one has $J=4b_0\lambda^2<0$,
since $\lambda=0$ is not a zero. Therefore $F_2>0$ by (4) of
REAL-MARK-WINDING. At infinity $F_2$ is again positive. The
normalized pair on the circle misses the negative vertical ray
and has degree zero. These conditions persist under a small
perturbation to general data. Together with the jumps this proves
(3) on both sign domains.

## 2. Removing the true first mark

At a simple marking the degree-six limiting pair has one finite
simple common linear factor. Removing it gives a degree-five
projective pair of degree
$$
                      d_0=-\sigma(I^-+I^+).                        \tag{4}
$$
For clarity, on a transverse path a simple zero looks in local
source coordinates like $sA+(\lambda-\lambda_0)B$ with $A,B$
independent. Across a short interval in $\lambda$ the angle
change of the projectivized pair tends to one half-turn of
opposite signs on the two sides as the interval shrinks after
letting $s\to0$. At $s=0$ after division the same short interval
contributes zero in the limit. Outside this interval the maps
converge to the divided projective map with their derivatives.
Thus the divided degree is the average of the two neighboring
degrees. This gives (4).

## 3. The contribution at infinity of a true end

Move along the real marked branch of LOG-PAIR-44 and use $z$
for its small parameter. The cross coefficient of the twenty is
$(1,r,\nu_1,\nu_2)$ with $r,\nu=O(z^3)$. The subleading and lower
coefficients in (2) have analytic variations. At the top of the
varying six-vector we have
$$
 [\lambda^2]w=2\nu,\quad
 [\lambda^2]\,(c,d)=2r\nu-r^2k,\quad
 [\lambda^2]e=2\nu_1\nu_2-hr^2 .
$$
Consequently $[\lambda^4]J=r^2$ and
$[\lambda^4]B_*=2r\nu=O(z^6)$. The next coefficient of $B_*$
tends to $-4w_*$. In the reciprocal chart $x=1/\lambda$ write
the homogeneous degree-seven pair in the form
$$
 (F_1,F_2)(1,x)=
 \left(-8\det(\nu,w_*)+O(z^4),\ O(z^6)\right)
       +x\left(B_1'(z),B_2'(z)\right)+O(x^2).
$$
Here $B_2'(0)=16(\|w_*\|^2+\det(k,q)^2)>0$.
The estimate for the second constant term follows by substituting
$[\lambda^2]w=O(z^3)$ and the three order-six leading terms above
in $Y_*$ and $R_1$. By LOG-PAIR-44 (5),
$$
            \det(\nu,w_*)=
              \frac{\tau_0}{h}z^3\det(k,q)\mathfrak l+O(z^4).
$$
The limiting data in these leading terms are those of the chosen
finite mark. Its linear factor is a unit near this chart origin
and can be removed without changing the projective map.

The position orientation near infinity is decreasing $x$. Thus
the additional projective turn relative to the divided limiting
map (4) is
$\operatorname{sgn}(\tau_0 z^3\det(k,q)\mathfrak l/h)$.
This follows either by the preceding simple-zero calculation with
the transverse displacement now of order three, or by using the
second component itself as the local coordinate. Its derivative
is positive before the orientation reversal, and at its zero the
first component has the displayed leading cubic term.
The minimum of the first square is
$\delta=-4a_0\tau_0 z+O(z^2)$. On the strictly positive side
$\operatorname{sgn}(\tau_0z)=-\operatorname{sgn}a_0$.
Adding this turn to (4) gives (1). Both sides are counted in
[LOG-END-FLUX](LOG-END-FLUX.md).
