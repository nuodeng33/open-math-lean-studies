# Shared prefixes, repeated products and real reflection limits

The first issue in a union of circuit images is which part of a
program one may hold fixed during real descent. We give a test for
three possible two-product endings, including limiting programs with
unbounded coefficients. In the degree-32 case it excludes **every**
real lift with a nearby canonical octic on one side of each of the
three generic C reflections. Other octics remain possible. The
conclusion concerns a neighborhood in **target and prefix together**,
not an omitted set in target space.

## 1. Setup at any degree scale

Work over the reals with $d\ge4$, and set
$$
 \widehat E=\langle1,X,\ldots,X^{d-2},X^d\rangle,\qquad
 1,X^d\in E\subseteq\widehat E,\qquad E_+=E\cap X\mathbb R[X].
$$
Suppose an available prefix space is
$$
  \mathcal V=E+\langle H,T\rangle,\qquad T=HL,
$$
where $L\in E_+$ is monic of degree d and H is monic of degree
$2d$, with no constant or next-to-leading term. Take the two
remaining products with operand degrees
$$
\begin{array}{c|cc}
 &\text{first}&\text{second}\\ \hline
 A&(3d,d)&(4d,4d)\\
 B&(3d,2d)&(5d,3d)\\
 C&(3d,3d)&(6d,2d).
\end{array}
$$
All linear combinations and the final readout in the available
registers are free. Use monic output Y of degree $8d$, modulo E.
Write $\mathrm{res}$ for coefficient $-1$ at infinity and
$[\,]_{>0},[\,]_+$ for the positive and nonnegative parts.
All square roots at infinity are the formal monic ones. Write
$$
  h=\mathrm{res}(H/L),\qquad
  \pi:\Pi_{2d}\longrightarrow\Pi_{2d}/(\widehat E+\langle H\rangle),
$$
where $\Pi_j$ consists of all polynomials through degree j. Assume
$h\ne0$. The map
$$
            v\longmapsto\pi(Lv),\qquad v\in\widehat E_+             \tag{1}
$$
is injective. Indeed $Lv=cH+e,\ e\in\widehat E$ gives $ch=0$
by division by L and the missing coefficient of degree $d-1$.
Then v is constant and hence zero.

For a fixed $\mathcal V$ of the indicated type, L is recovered
by taking the positive quotient of a monic degree-$3d$ representative
by a monic degree-$2d$ one. Lower changes of these representatives
do not affect that quotient. The unique constant-free H with
$HL\in\mathcal V$ then follows from (1). The number h does not
change upon adding a member of E to H. These recoveries are continuous
within the fixed pivot stratum at a point where the stated linear
system has full column rank. Merely specifying H does not in general
specify $\mathcal V$.

### Exact four-product spaces, including the singular prefix

For degree 32 normalize the quartic to $X^4$ by translation and
old basis changes. Let $E=\langle1,X,X^2,X^4\rangle$,
$R=X^8+A X^6+B X^5+\chi X^3$, and let M be the reduced monic
degree-12 member with coefficients at $8,4,2,1,0$ zero.
The space $E+\langle R,M\rangle$ is obtainable with successive pivots
$2,4,8,12$ if and only if $M_{11}=0$ and, with
$k=M_{10}-A,\ l=M_9-B,\ L=X^4+kX^2+lX$, one has
$$
              M-RL\in E+\langle R\rangle+L E_+ .
$$
Indeed R is available modulo E by the
[real octic formula](SPACE-DESCENT.md#3-six-and-seven-products).
After removing constants the fourth product must be
$(R+u)L$ with $u\in E_+$, and its high slots force the specified
L. Conversely the displayed linear test produces exactly this gate.
It includes $M_7=\chi+A l+B k$. The remaining three equations have
coefficient matrix
$$
             \begin{pmatrix}k-A&1&0\\l-B&0&1\\-\chi&l&k\end{pmatrix}
$$
on $u_4,u_2,u_1$ after projecting away $E,R$.
Its determinant is $-h$. At $h=0$ its rank is two and consistency
is still necessary and sufficient. At $h\ne0$, $H=R+u$ is the
unique normalized octic. The centering used here is forced by
a centered target in each of the three dominant endings, since
the degree-31 coefficient of the monic output is eight times the
cubic coefficient of the original monic quartic.

All statements below are necessary tests for these endings, conditional
on the prefix. No claim is made that every choice of $E,H,L$ is
attainable at a prescribed budget. If the actual prefix is smaller,
one can use the necessary tests upon embedding it into the displayed
space, provided the stated operand degrees still apply.

## 2. Head identities and the distinction between H and the whole prefix

Write $S=\sqrt Y$. The A ending necessarily has
$$
                             \mathrm{res}(S/H)=0 .                 \tag{2}
$$
Its two monic final inputs have common part of degree $4d$
given by the fifth register (the first of the last two products),
and differ by a member of $\mathcal V$. Taking their mean M gives
$S=M+$ terms of degree at most $2d$ with the $2d-1$ term
absent. Indeed the half-difference has degree at most $3d$ and
lacks the next slot, and the lower readout has degree at most $4d$.
With the first product written as $(T+a'H+w)(e+c)$, where
$w\in E,\ e\in E_+$ is monic of degree d, this gives
$$
                S/H=Le+a'e+c' L+O(1)
$$
for some $c'$, with no term at $-1$. Here products of two
elements of E divided by H have degree at most zero and no
coefficient at $-1$. This proves (2).

The B and C endings can be written with
$$
 R=H+W,\quad D=R+\lambda,\quad
 P=T+aH+v,\quad Z=qH+u,\qquad W,v,u\in E_+.
$$
Their common form, with the last term depending on the order, is
$$
 Y=D(P^2-Z^2)+\gamma RP+\mathcal A\bmod E,\quad
 \begin{cases}
 B:\ \mathcal A\in\mathcal V+\langle RZ\rangle+(P+\varepsilon Z)E_+,
                          \qquad \varepsilon=\pm1,\\
 C:\ \mathcal A\in\mathcal V+\langle RH\rangle+RE_+ .
 \end{cases}                                                      \tag{3}
$$
For B the two degree-$3d$ factors, after removal of constants,
are $P\pm Z$, and the degree-$2d$ factor modulo constants is R.
A term $T(P+\varepsilon Z)$ is absorbed by replacing T by
$P-\varepsilon Z$ plus a combination of H and E. This can change
the effective constant $\lambda$. Replace H in the other products
by $R-W$. The remaining free terms give (3). For C the degree-$2d$
factor is D after absorbing the readout on the first product.
Its correction terms are $D\mathcal V+\mathcal V$, giving (3)
because $T=P-aH-v$. In C this form is sufficient as well.
The derivation allows $q=0$.

In particular, with $r=\sqrt D$,
$$
         S/H=rL+ar+O(1),\qquad
         \mathrm{res}(S/H)=\mathrm{res}(rL)+a\,\mathrm{res}(r).
                                                                    \tag{4}
$$
Indeed the correction from $Z^2$ has degree at most zero in S/H
and has no $-1$ slot. Also $rv/H$ has this property. In B and C
the positive quotient $[S/H^{3/2}]_{>0}$ recovers L, since
$r/H^{1/2}=1+O(X^{-d})$. Thus B and C with a common H at the
same target already share L.

For A and either B or C to share the **whole prefix**, comparison
above degree d in $S/H$ forces $e=[r]_{>0}$. Comparing degree
$d-1$ next forces $\mathrm{res}(r)=0$. Consequently
$$
          [r]_{>0}\in E_+,\qquad D-[r]_{>0}^2\in\widehat E,\qquad
                         \mathrm{res}(Lr)=0.                       \tag{5}
$$
For a common H with different L's, (2) still holds, but the above
argument for (5) does not apply. All comparisons use finite Laurent
coefficients and persist at finite limits of the named quantities.

## 3. A shared real sign and a unique C solution at fixed H

Here we give the head calculation for general d. At $d=4$ its
starting point is [J44F §§1,3](../degree32/function-field-abc/J44F/README.md).
Require
$$
                \sigma=\mathrm{res}(WL^2/H)\ne0 .
$$
This guard will be computed from the target and H. Set $K=q^2$,
$N=qu$, and take the following successive expressions:
$$
\begin{aligned}
 a&=\mathrm{res}(Y/T^2)/(2h),&
 W&=[Y/T^2-H-2aH/L]_{>0},\\
 F_1&=Y-R(T+aH)^2,& K&=-\mathrm{res}(F_1/(HT))/h,\\
 v_0&=\tfrac12[(F_1+KRH^2)/(HT)]_{>0},&
 G_1&=Y-R((T+aH+v_0)^2-KH^2),\\
 m&=\mathrm{res}(G_1/(RH))/(2\sigma),&
 v&=v_0+mL,\qquad \lambda=-2m,\\
 N_0&=[m(WL^2/R+aL)-G_1/(2RH)]_{>0},&
 N&=N_0+nL,\qquad \gamma=2n-2a\lambda .
\end{aligned}                                                       \tag{6}
$$
For necessity, division of (3) successively by $T^2,HT,RH$
in the indicated remainders gives, up to terms of degree at most
zero with no $-1$ coefficient,
$$
 H+W+2aH/L,\quad 2v-KR/L+\lambda L,\quad
       2m(WL^2/R+aL)-2N+(2a\lambda+\gamma)L .
$$
In the third step the terms $2mRTL+\lambda T^2$ combine to
$2mWHL^2$. Also $\mathrm{res}(WL^2/R)=\sigma$, since their
difference uses $W^2L^2/(RH)$ of degree at most zero with
no $-1$ term. These calculations use no division by q.
An extracted positive part outside the required space is a failure.

In particular **$K<0$ rules out both real endings at that H**.
For $K=0$ an actual solution must have $N=0$. For $K\ne0$
write
$$
 C(n)=Y-D(P^2-KH^2-2HN)-\gamma RP,\qquad
 F(n)=KC(n)+DN^2 .
$$
We have $C(n)-C(0)=2n(\lambda T-R(aH+v))$.
For an actual solution $F(n)=K\mathcal A\bmod E$.
Every summand allowed for $\mathcal A$ in (3) has zero residue
after division by H. Therefore
$$
          \mathrm{res}(W N^2/H)+K\,\mathrm{res}(C(0)/H)=0.          \tag{7}
$$
The leading coefficient in n is $\sigma$. For C alone, division
by H and application of $\pi$ also give
$$
                   \pi(N^2)+K\,\pi([C(0)/H]_+)=0 .                 \tag{8}
$$
Here $[ (W+\lambda)N^2/H]_+\in\widehat E$, and the quotient of
the displayed difference $C(n)-C(0)$ belongs to
$\langle H,\widehat E\rangle$. The quotient of every C readout
belongs to this same space. In applying $\pi$, the relevant
polynomial parts have degree at most $2d$ by (3), even when a
different value of n is inserted.

If $N_0\notin\mathbb R L$, subtract $\pi(L^2)/\sigma$ times
(7) from (8). The linear coefficient is
$$
                 2\pi\big(L(N_0-\mathrm{res}(W N_0L/H)L/\sigma)\big),
$$
nonzero by (1). Thus **at most one n** is possible in C.
The high data, the pair $q,u$ up to simultaneous sign, and the
low residual are then fixed for $K\ne0$.
The C coefficients on $T,H,RH,RE_+$ are unique modulo E:
a relation forces the coefficient on RH to vanish by its degree,
then its $RE_+$ multiplier must be a scalar multiple of L
by division by H at strictly positive degrees. But $RL=T+WL$
and $WL\notin\langle H,\widehat E\rangle$ since $\sigma\ne0$.
This is uniqueness in the displayed normalization, not in raw weights.

## 4. A general obstruction to a B rescue at a C reflection

Consider limiting data $(Y,H)$ where (6) has $h\sigma\ne0$
and $K=0$. Suppose a root of (7) gives
$$
 N=m_*,\qquad
 0\ne m_*\in E_+,\qquad m_*\notin\mathbb R L,\qquad
 \pi(m_*^2)=0,\qquad
 m_*^2\notin\langle 1,L,m_*\rangle .                               \tag{9}
$$
Then **no sequence** of B solutions can tend to this target and
this H simultaneously. This includes both orders, moving prefixes,
unbounded coefficients and all real choices of scale. The other
possible root of (7) needs no genericity assumption.

Indeed, along a proposed sequence the quantities recovered by (6)
are bounded apart from the as yet undetermined n. Equation (7) bounds
n as well. Actual $q=0$ solutions are locally impossible since
$N_0\notin\mathbb R L$, so take a subsequence with
$K>0,\ q\to0$ and $N\to N_*=m_*+\eta L$.
Write $D,R,P,V$ with their moving values, using
$V=\mathcal V$ for the prefix in this paragraph. The B equation
for F is
$$
 F(n)=zR(KH+N)+(qP+\varepsilon(KH+N))w\pmod V,
                              \qquad w\in E_+.                      \tag{10}
$$
Here z and w need not be bounded.

The rows above $3d$ give $qw=O(1+|Kz|)$, in any fixed
coefficient norm. Indeed $R N,H w,Nw$ have degree at most
$3d$, and the strictly positive quotient by the monic P recovers
the multiplier from the higher slots. Now divide by H and take
the polynomial part, modulo $\langle 1,L\rangle$.
This kills V. The contribution from $RN$ is N modulo constants
because $WN/H$ has degree at most zero. The $Nw$ term likewise
disappears, while the terms involving $qw,Kw,Kz$ are bounded by
$O(1+|Kz|)$. Since $N_*\notin\mathbb R L$, we conclude
$|z|=O(1+|Kz|)$. Thus z and $qw$ are bounded.

Pass to limits $z_*,S_*=\lim qw$. Multiplying (10) by q gives
$\pi(N_*S_*)=0$. In (10) itself take the polynomial parts after
division by H, now modulo $\langle H,\widehat E\rangle$.
It follows that $\pi(N_*^2)=\pi(LS_*)$.
Using (9) and (1) gives
$$
       S_*=2\eta m_*+\eta^2 L,\qquad
       0=\pi(N_* S_*)=\eta^2\pi(L(3m_*+\eta L)).
$$
Consequently $\eta=0,\ S_*=0$. In particular the possible other
root of (7) cannot help. Any $m_*$ of degree d now contradicts
the degree $4d$ slot of (10). For smaller degree,
$\pi(m_*^2)=0$ implies $m_*^2\in\widehat E$.
Divide (10) again by H modulo $\langle1,L\rangle$.
At the limit $[(W+\lambda)m_*^2/H]_+$ is constant and we obtain
$m_*^2\in\langle1,L,m_*\rangle$, contrary to (9).

For C, (7)–(8) force $N\to m_*$ along every actual sequence
with these limiting data, and $\pi(N^2)=O(K)$ in the moving
prefix. For a general choice of E there may be many directions
with $\pi(m_*^2)=0$, including singular components, so this
estimate alone does not give a nonsingular parametrization of the
C boundary. The following instance makes the additional step.

## 5. Three simultaneous exclusions with a moving octic at degree 32

Take $d=4,\ E=\widehat E=\langle1,X,X^2,X^4\rangle$, and
$$
     H=X^8+A X^6+B X^5+c_4X^4+\chi X^3+c_2X^2+c_1X,\qquad
     L=X^4+kX^2+lX .
$$
Here A and B in coefficient formulas are scalars, not chart names.
Use the three real half-charts of [J44AE §5](../degree32/function-field-abc/J44AE/README.md).
To avoid name conflicts denote the mean there by J:
$$
      Y=D(J^2-2e w-tw^2+K_j+V_0)+\beta J\bmod E.                   \tag{11}
$$
The monic octic D differs from H by an element of E. J is monic of
degree 12 with $J_{11}=0$ and
$J_7=\chi+A J_9+B J_{10}-2AB$.
The prefix is $\langle E,D,J\rangle=\langle E,H,T\rangle$
and $J=P+\mathrm{const}$. Here $V_0\in E+\langle D\rangle$.

* For $j=1,2$ use $e=X^j,\ w\in\langle D,X^4,X^{3-j}\rangle$,
  $K_j=0$.
* For $j=4$ use $e=X^4+(A X^2+B X)/2$,
  $w\in\langle D,X^2,X\rangle,\ \chi=AB/2+t\tau,\ K_j=\tau X^3$.

For $t>0$ the actual difference is $Z=e/\sqrt t+\sqrt t\,w$
up to sign and a constant. The term $e^2/t+K_j$ belongs to
$E+\langle D\rangle$ in either case. The passage to (3) includes
absorbing the constant of J as a coefficient of DT and changing
the other readout coefficients. Conversely in C the coefficient
of DT fixes this constant by a factor of two, and the coefficient
of T outside D gives $\beta$. Thus these are the same
normalizations up to these changes.

**Conclusion.** At a general real parameter point of any of the
three $t=0$ slices of (11), let $Y_*,H_*$ be its target and
canonical octic. There are neighborhoods of $Y_*,H_*$ in which
the side $t<0$, using the local inverse of (11), has no ordered
real A, B or C solution with H in that octic neighborhood.
Every sufficiently close target on the side $t>0$ has a C
solution with nearby H. This is also an obstruction for the
corresponding joint closures in the target and H variables on
the open negative side. The conclusion concerns the original
ordered histories after the indicated normalization.

Here are the guards and the proof.

1. Work at $h\sigma\ne0$, with $x=[X^8]w\ne0$. In (11) with
   $t>0$ one has $q=\sqrt t\,x,\ K=tx^2$ and $N\to m_*=xe$
   at $t=0$. The formulas (6)–(8) hold in the limit. In particular
   (9) holds, using $l\ne0$ for $j=2$, and using $L\ne e$
   for $j=4$. The latter follows from $h\ne0$, since
   $H-e^2\in E$ there. Section 4 excludes B even as a limit.
2. Write $r_i=[X^i]\sqrt D$. At a B or C target one has
   $$
   \mathrm{res}(S/H)
    =(k-A/2)r_{-3}+(l-B/2)r_{-2}+(a-r_0)r_{-1},\qquad
   r_{-1}=(2\chi-AB)/4 .                                          \tag{12}
   $$
   This follows from (4) and the vanishing of the residue of $r^2$.
   A common whole prefix forces $2\chi=AB$ by (5), precisely the
   octic square condition $H\equiv e_4^2\bmod E$, with
   $e_4=X^4+(A X^2+B X)/2$.
   More strongly, at all three general reflection points the right
   side of (12) is nonzero. This excludes even a moving A prefix
   with H tending to $H_*$, by (2), with no control of its L needed.
3. For a C sequence approaching $Y_*,H_*$, (8) gives
   $$
    N=pX^4+iX^2+j'X,\qquad
    (2pi-Ap^2,\ 2pj'-Bp^2,\ 2ij'-\chi p^2)=O(K).                  \tag{13}
   $$
   The limit is $xe$ by §4. For $e=X$, the second and third
   entries force $p,i=O(K)$, and for $e=X^2$ the first and third
   force $p,j'=O(K)$. For $e=e_4$, the first two give
   $i=Ap/2+O(K),\ j'=Bp/2+O(K)$, then
   $\chi-AB/2=O(K)$.
   Write $Z=qH+N/q$ in the moving basis $D,X^4,X^2,X$
   modulo constants. Its coefficient $\omega$ on $X^j$ obeys
   $q\omega\to x$. Subtracting $\omega e$ leaves only
   $O(|q|)$ coefficients by (13), since changing H to D adds
   $O(|q|)$ in the three lower slots. Thus after choosing the
   sign of Z we have exactly the form in (11), with
   $t=\omega^{-2}>0$, bounded w and, for $j=4$, bounded $\tau$.
4. No unbounded remaining readout or distinct limiting chart point
   is concealed here. At fixed limiting high data the coefficient of
   D in w tends to x. The degree-20 slot fixes the constant of J,
   since its coefficient is 2 and all other possible contributions
   there are known. In the residual the columns of $V_0$ after
   multiplication by D, together with J, are independent modulo E.
   In fact $J\bmod D$ differs from $-WL\bmod D$ by E, and
   $WL\notin\langle H,E\rangle$ by $\sigma\ne0$.
   Hence bounded residual forces bounded readout. For uniqueness of
   the remaining w and $\tau$ at the limit, the same reduction
   modulo D first fixes $\beta$. The leftover tests are the
   independence modulo $\langle H,E\rangle$ of
   $X^5,X^3$ for $j=1$, of $X^6,X^3$ for $j=2$, and of
   $e_4X^2,e_4X,X^3$ for $j=4$. Each follows at once by
   degree comparison. Then $V_0$ is fixed as well. Consequently
   every such C sequence converges in chart (11) to the given point
   after exchange, and the local inverse forces $t>0$.

The needed open conditions occur simultaneously on each real slice.
Indeed the prefix can be freely parametrized by H and L with only
$\chi=AB/2$ imposed for $j=4$, and D can be moved by arbitrary
members of E. Given this prefix one can take $J=T+aH+v+\mathrm{const}$.
The guard $h=\chi-Al-Bk+2kl$ is nontrivial, also after specializing
$\chi=AB/2$. The guard $\sigma$ is a nonzero linear form in W
when $h\ne0$. To see this, the pairing
$(W,U)\mapsto\mathrm{res}(WU/H)$ between $E_+$ and
$\Pi_8^{\rm gap}/\langle H,E\rangle$ is perfect, where the gap is
degree 7. In the three slots $6,5,3$ and with $W=X,X^2,X^4$
its matrix is triangular with unit diagonal. Use (1) on $L^2$.
The coefficients $r_{-3},r_{-2}$ vary independently with
$D_1,D_2$ by triangular equations with diagonal $1/2$.
Thus (12) is generically nonzero since $k\ne A/2$ is allowed
on each slice. The other scalar nonvanishings are immediate.
Finally use the existing nonzero Jacobian checks for (11) in
J44AE §5, ensuring a local inverse at a general point. The
passage to normal form and back only needs the displayed open guards
for this proof.

The distinction between actual and specified prefixes matters.
An arbitrary sequence of different canonical octics, or one escaping
to infinity, has not been excluded. Other histories at exceptional
targets have not been tested either. Even the simultaneous negative
side proved here does not settle real density.

## 6. A generic separating label across the three endings

There is a stronger statement for $E=\widehat E$. In the normalized
families just described, at a general target Y, any one specified H
occurs in **at most one normalized solution across A, B and C**, up
to the two input swaps of the equal-degree products in A or C.
This statement also holds over the complex numbers. The sign test in
§3 is still needed for descent. A real H identifies a conjugation-fixed
orbit but need not identify a real ordered solution.

For the count, use (3) with
$$
 \begin{array}{ll}
 B:& \mathcal A=\xi RZ+(P+Z)w+\rho T+\rho' H,\quad w\in E_+,\\
 C:& \mathcal A=\xi RH+Rw+\rho T+\rho' H,\quad w\in E_+ .
 \end{array}
$$
The two possible signs are included in B by changing the sign of Z.
These normalizations are realized by the actual endings when
the prefix is available. For B, use $P+Z$ as the final
degree-$3d$ input and $D(P-Z)$ as the preceding product.
The term $\gamma RP+\xi RZ$ is obtained modulo the old readout
by adding a constant in the final input, and a multiple of R
to the other final input. Their coefficients on $RP$ agree
and those on $RZ$ have opposite signs. Add w there too.
For C use the recovery following (3).
Each family has $3d-4$ prefix parameters and $4d+3$ others.
The target has $7d-1$ free coordinates. In the proof one can
work on any nonempty Zariski open in each of these parameter spaces.
A proper source subset cannot dominate the target. If a whole family
does not dominate, omit its image in the generic statement.

For B and C use $h\sigma K\ne0,\ N_0\notin\mathbb C L$.
The latter follows generically from the free u. The guard $\sigma$
is nontrivial by (1) and the perfect pairing of $E_+$ with the
gap quotient via $\mathrm{res}(W\,\cdot\,/H)$. Indeed the free
remainder slots after removing H and E are $d-1,d+1,\ldots,2d-2$
and their complementary degrees to $2d-1$ are exactly the
exponents of $E_+$. The pairing is triangular after reversing order.
At fixed H, (6) and (7) leave only finitely many possible data down
to n, even before using w or the last readout parameters.
The B version of (8) has right side $K\pi(Lw)$. Thus for an
alternative B candidate, w is uniquely determined once n is chosen.
For an alternative C candidate the right side must vanish. A general
B source cannot have such a C partner: varying w with the earlier
parameters fixed varies the left side for any chosen n by the
injective map $K\pi(L\,\cdot\,)$, while the list of n's is unchanged.

For two B candidates with different n, hold all parameters of the
first except $\xi$ fixed. The finite list of choices, including
the alternative w, stays fixed. The lines of $RZ$ and $RZ'$
modulo the old space are distinct, since normalizing the leading
coefficients leaves a nonzero multiple of $RL$ in their difference
and $\sigma\ne0$. Hence at most one $\xi$ works per alternative.
For the same n the alternative w equals w. Opposite choices of Z
would require $Zw\in\mathcal V$, by first comparing the degree
$4d$ slot to eliminate the $RZ$ coefficient. Division by H
forces $w\in\mathbb C L$, excluded generically. The same Z
gives the identical solution. The C uniqueness was proved in §3.
A cannot share H with either family generically by (2) and (4):
the right side of (4) is affine in the free a with slope
$\mathrm{res}(r)$ generically nonzero, as is seen by varying
the degree $d-1$ coefficient of H.

For A use the normalization
$$
\begin{aligned}
 J&=(L+\omega)(e+\gamma),\quad G=HJ,\quad
 M=G+V+c,\qquad e\in E_+\text{ monic of degree }d,\\
 Y&=M^2-(qT+jH+U)^2+\rho T+\rho'H\bmod E .
\end{aligned}
$$
Here $U\in E_+$, V has degree at most $2d$ with no constant
or degree $2d-1$ coefficient, and the other symbols are scalars.
Indeed this is the mean of the two final inputs after absorbing the
previous product's readout into a constant. A constant in their
half-difference is absorbed by the old readout. Conversely V is free
when $h_e=\mathrm{res}(H/e)\ne0$, by (1) with e in place of L
and equality of the dimensions of its source and the gap quotient.
Again the count is $7d-1$.

At fixed H, $[S/H]_{>0}$ gives the positive part of J.
There are generically finitely many choices of its two factors.
Their parameter count equals $2d-2$, the number of positive
slots below the top apart from the gap. At the pair $X^d,X^d+X+1$
an infinitesimal change keeping the product constant modulo constants
would require the variation of the first factor modulo $X^d$
to be a scalar multiple of the inverse of $1+X$. Its term of degree
$d-1$ forces that scalar to be zero, then both variations vanish.
This proves dominance and generic finiteness for this factor calculation.

Put $\lambda=-q^2,\ \mu=-2qj$. Since
$\mathrm{res}(HT/G)=h_e$, division gives
$$
 \mu=\frac{\mathrm{res}(Y/G)-\lambda\,\mathrm{res}(T^2/G)}{h_e},
 \quad
 V=\frac12[(Y-G^2-\lambda T^2-\mu HT)/G]_{>0},\quad
                 \mathrm{res}((Y-V^2)/H)=0.                       \tag{14}
$$
The last equation is generically quadratic in $\lambda$.
For its leading coefficient take $H=X^{2d}+X^{2d-3}+X^{d-1}$,
$L=X^d+X,\ e=X^d,\ \omega=\gamma=0$. Then $h_e=1$,
the slope of V is
$-\tfrac12(H+X^{d+1}+X^{d-2})$, and the residue of the
square of that slope divided by H is $1/4$.
Also $\mu(0)\ne0$ generically, by varying j. These are generic
tests on each candidate in the dominant family, so exceptions
may be removed from the target as above.

Now vary $c,U,\rho,\rho'$ freely, with the earlier choices fixed.
All preceding tests for every candidate are unchanged: output
increments have degree at most $4d$, with gap at $4d-1$, and
zero residue after division by H. The last assertion follows directly
from the formula for Y. For each of the finitely many candidates
take
$$
        D_*=[(Y-(G+V)^2+H^2(qL+j)^2)/H]_+ .
$$
Its affine variation space is
$$
 \mathcal W=\langle 1,L,J,(L+\delta)E_+\rangle
           =\langle 1,L,e,(L+\delta)E_+\rangle,\qquad
                    \delta=j/q=\mu/(2\lambda).
$$
Indeed the variable terms are $2cJ-2q(L+\delta)U+\rho L$
modulo constants, with $\rho'$ supplying the constants.
Use $q\ne0,\ \omega\ne\delta,\ L\ne e$.
The intersection of $\mathcal W$ with E is
$\langle1,L,e\rangle$, since any nonzero element of
$(L+\delta)E_+$ has degree above d. The constant from the division includes
$2c[V/H]_+-[U^2/H]_+$. Replace $\rho'$ by
$\rho'+2c[V/H]_+-[U^2/H]_+$, an invertible triangular change.
In these coordinates the parameter-to-quotient affine map has full
rank $d+2$. An alternative candidate over
general parameters must have the very same variation space, since
the two quotient expressions differ only by a fixed translation.

Thus $L',e'$ are monic in $\langle L,e\rangle$, and equality
of the two positive products forces their sum first by the degree
$2d-2$ coefficient, using $\deg(L-e)=d-2$. They are then L and e
in some order, since $(L-e)^2\notin\langle1,L,e\rangle$ generically.
For $d>4$ use degree, and for $d=4$ use the cubic term.
The swapped order cannot preserve $\mathcal W$: matching
$(L+\delta)X$ would force the multiplier of $e+\delta'$
to be X by degree, leaving a nonzero term at $d-1$.
With L and e fixed the product determines $\omega,\gamma$.
Matching all $(L+\delta)u,\ u\in E_+$, forces identical multipliers
u by degree, so $\delta=\delta'$ since $E_+$ is larger than
$\langle L,e\rangle$. Now $\mu(0)\ne0$ in (14) forces
$\lambda=\lambda'$. All parameters agree up to the simultaneous
sign of $q,j,U$. This proves the generic assertion.
