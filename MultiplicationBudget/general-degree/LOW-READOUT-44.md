# Outer-scale classification of all unbounded readouts at degree 44

Use the centered monic real seven-product problem and the smooth
separating patch transverse to the cubic of
[OUTER-44](OUTER-44.md). Consider ordinary approaches to a general
point of the patch with bounded prefixes
$$
 L=X^4+l X^2+m X,\quad
 H=L^2+(uX^2+vX)L+hX^3+C,\quad C\in\langle L,X^2,X\rangle,\quad T=HL.
$$
Use $\mathcal V=\langle T,H,L,X^2,X,1\rangle$, and write
$$
 Y=FG+W,\quad \deg F=24,\quad \deg G=20,\qquad
 W=A T+B H+C_4 L+C_2 X^2+C_1 X+C_0 .
$$
Both factors are monic. In this note $\|W\|\to\infty$.
Earlier results [OUTER-44](OUTER-44.md),
[BALANCE-44](BALANCE-44.md) and [SMALL-44](SMALL-44.md)
restrict the eventual **ordinary** direction of $W$ to the free
readout space. Here we resolve the different possible degrees that
can compete on the **largest root scale**, allowing both the quartic
and the constant to dominate in ordinary norm. There is no lower
bound on $|h|$.

Let
$$
 t^{-1}=\max\big\{|A|^{1/32},|B|^{1/36},|C_4|^{1/40},
            |C_2|^{1/42},|C_1|^{1/43},|C_0|^{1/44}\big\}.
$$
Write $\lambda,\mu,\gamma,\rho$ for the limits of
$t^{32}A,t^{36}B,t^{40}C_4,t^{44}C_0$ along convergent subsequences.
Take $x=tX,\ z=x^4$. Denote the limiting monic polynomials
$t^{24}F(x/t),t^{20}G(x/t)$ by $P,Q$.

**Theorem.** At least one of $\lambda,\mu,\gamma,\rho$ is nonzero.
Only the following three forms are possible. The displayed
parameters are real.

* For some $d,f$, not both zero,
  $$
  \begin{aligned}
  P&=z^6-dz^3-fz+d^2,\qquad Q=z^5+dz^2+f,\\
  (\lambda,\mu,\gamma,\rho)&=(2df,-d^3,f^2,-d^2 f).
  \end{aligned}                                                     \tag{1}
  $$
  If $f\ne0$ then $h\to0$.
* For some $e\ne0$,
  $$
    P=z^2(z^4-e),\quad Q=z(z^4+e),\qquad
            (\lambda,\mu,\gamma,\rho)=(e^2,0,0,0).
                                                                        \tag{2}
  $$
  Here $h-uv/2\to0$.
* For some $c>0$, $j^2=2c$,
  $$
    P=x^4(x^{20}-jx^{10}+c),\quad Q=x^{20}+jx^{10}+c,\qquad
    (\lambda,\mu,\gamma,\rho)=(0,0,-c^2,0).
                                                                        \tag{3}
  $$
  Here $m\to0$.

Thus, when the constant survives at the largest scale, the entire
four-entry list is determined by $d,f$ in (1). After scaling this
leaves just one continuous parameter. In particular the constant
cannot be the only term at that scale. When the constant vanishes,
there are only finitely many possibilities up to scaling, each with
a single surviving readout degree. In particular **two or more
competing degrees on the outer scale are impossible for an ordinary
quartic direction**. This follows since $C_0=O(C_4)$ in that case.
A related bound for ordinary constant directions is
$$
   |C_0|=O\!\left(\max\{|A|^{44/32},|B|^{44/36},|C_4|^{44/40}\}\right).
$$
[TEN-ORBIT-44](TEN-ORBIT-44.md) eliminates (3) entirely and
[SECOND-SCALE-44](SECOND-SCALE-44.md) refines the first two
cases. These are necessary conditions. The existence of a separating
boundary, or even of an approach of any particular listed form,
is not asserted.

## 1. Low coefficients, the normal and the scaled supports

Take convergent subsequences of the bounded data whenever needed.
We use $11m+4v=Y_{41}\ne0$ and $h-7uv/11\ne0$ at the limit.
The first identity follows by looking at the third drop of
$H^4L^3$, the second from the fifth logarithmic drop as in OUTER-44.

The scaled factors are bounded since the monic scaled product is
bounded in coefficients, hence in roots. If the first three
nonconstant coefficients of $F$ were unbounded after multiplication
by $t^{20}$, then $F-F(0)$ divided by its coefficient norm would
have a nonzero limit of degree at most three. By varying $G$
along old vectors and subtracting the constant contribution by
the old readout, the conormal $n$ would annihilate that limit times
$\mathcal V$. As $n(1)=n(X)=n(X^2)=0$ and $n(X^3)=1$, testing
$1,X,X^2$ rules this out. The corresponding bound for $G$ is
$O(t^{-16})$. Therefore $C_1,C_2=O(t^{-40})$ by the product.
In particular
$$
                  PQ=z^{11}-\lambda z^3-\mu z^2-\gamma z-\rho.       \tag{4}
$$
Some coefficient on the right below degree eleven is nonzero
by the definition of $t$.

For each limiting factor the corresponding normalized nonconstant
part, $t^{20}(F-F(0))$ or $t^{16}(G-G(0))$ in the **original**
variable, tends along subsequences to a quartic or to zero.
The cubic coefficient vanishes by $n(\mathcal V)=0$ and $n(X^3)=1$.
Pairing with $X^2,X$ shows that both limits are multiples, by
$[x^4]P,[x^4]Q$ respectively, of a common
$$
             L+\alpha X^2+\beta X .
$$
Indeed $n(LX^2)=-\beta,\ n(LX)=-\alpha$ when either limit is
nonzero. In that case pairing also with $L$ gives
$$
                  h=\alpha v+\beta u-2\alpha\beta                 \tag{5}
$$
at the limit. When both limits are zero, choose any $\alpha,\beta$
satisfying (5), which is still possible. The line argument uses
only moving the opposite factor in $\mathcal V$ and the readout
in the same space. It does not use limits of the product positions.

The high tests of BALANCE-44 §2 still give the supports
$$
 \begin{array}{ll}
 P:&24,20,16,14,13,12,11,10,9,8,6,5,4,\\
 Q:&20,16,12,10,9,8,6,5,4
 \end{array}
$$
together with a possible constant in each. In fact the old
direct basis after scaling has bounded coefficients with
distinct monic pivots. The product fixes the further high
zeros for $G$ by drops $6,7,9$. Slots $1,2,3$ in the limits
vanish by the bounds just shown.

## 2. When the scaled polynomials are not polynomials in $z$

If $\rho=\gamma=0$ and $\mu\ne0$, the total order at zero in
$x$ is eight and must split as $0+8,4+4$ or $8+0$ by the supports.
On removing those powers of $x$, the degree-twelve and degree-sixteen
divisor arguments of BALANCE-44 §2 apply verbatim, up to a common
nonzero scaling of $x$. They use only these supports and (4).
If $\rho=\gamma=\mu=0$ the 32 nonzero roots have vanishing
first and second sums in each assigned group by the high zeros.
The independence argument of OUTER-44 §1 puts each group into
quartets, and hence the zero multiplicities are multiples of four
as well. These cases give polynomials in $z$.

In the rest of this section put $k=0$ if $\rho\ne0$, $k=1$
otherwise, so $\Pi(z)=PQ/z^k$ is monic of degree $11-k$ and
has nonzero constant. For $k=1$ the zero root of multiplicity
four in $x$ all belongs to one of the two factors.
Let $Q_*$ be $Q$ with any zero roots removed.
It has degree 16 or 20, and can be written
$$
        Q_*=L_n(z)+x^6 N(z)+x^5 M(z),\qquad n=4\text{ or }5.
$$
Here $N,M$ have degree at most $n-4$ and $L_n$ is monic.
For degree 16, the additional missing slots $x,x^2$ in $Q_*$
follow by dividing the product by $x^4$ and using the low zeros
of $P$ with its nonzero constant.

**Excluding odd powers.** Put $w=x^2$. If $M\ne0$ let
$D_0=\gcd(L_n(w^2)+w^3N(w^2),M(w^2))$.
By taking the least common multiple of $Q_*(x),Q_*(-x)$,
$$
           D_0\Pi=Q_*(x)Q_*(-x)B_0
$$
for a polynomial $B_0$ in $w$. The degree of $D_0$ is at most
two, and in degree two $D_0$ is even. The ratio $B_0/D_0$
has order $0,2$ or $4$, and has missing drops one and three,
since the product of the conjugates has those missing drops.
In order four $n=4$ and $D_0$ is constant. In orders zero
and two, polynomial division shows that the ratio is even:
if the denominator has degree one, the coefficient at $w^{-1}$
vanishes, and if it has degree two any remainder is constant.
Thus $Q_*(x)Q_*(-x)$ is even in $w$. Its odd part forces
$2L_n N=zM^2$, impossible by the degrees. Hence $M=0$.

Suppose $N\ne0$. Removing any common factor of $L_n,N$, and
using both conjugates under $w\mapsto-w$, gives one of the forms
$$
       \Pi=M_j(z)\big(U_i(z)^2-z^3 V(z)^2\big),                    \tag{6}
$$
where $M_j,U_i$ are monic of degrees $j,i$.
For $i=4$, $V$ is a nonzero constant. There are two
possibilities, $j=2$ when $k=1$ and $j=3$ when $k=0$.
For $i=5$ one has $V=uz+v$ in temporary scalar notation.
Here $j=0$ or $1$ respectively.

When $i=5,j=0$, the first four zero coefficients give
$U_5=z^5+c$. The next two give $2c=u^2$ and $uv=0$.
Thus $v=0$ and one obtains (3). For $i=4,j=2$, write
$M_2=z^2+a z+y$. The first four zero coefficients of $\Pi$
fix $U_4$, and the next fixes $V^2$. If $a=0$ it gives zero.
Otherwise scale $a$ to one. The next two tested coefficients
have gcd one in $y$, as checked in
[readout44_split.py](readout44_split.py).

**The odd equations at the next order.** Temporarily write
$P_i,Q_i$ for coefficients in $x$. For the remaining cases
with $k=0$ set $U_t,V_t$ equal to the odd parts of the two
scaled factors, divided by $t^3$. Multiplying by the opposite
even parts gives the following linear system at the limit,
with $U,V$ of odd degrees at most $23,19$:
$$
 \begin{aligned}
  UQ+VP&=(11m+4v)x^{41}-\lambda(3m+v)x^9-\mu(2m+v)x^5+\xi x,\\
  U_{23}&=U_{19}=U_{15}=0,\quad U_{21}=6m+2v,\quad
  U_{17}=P_{20}(5m+2v),\\
  U_7&=P_{10}(2m+v),\qquad V_7=Q_{10}(2m+v).
 \end{aligned}                                                       \tag{7}
$$
Here $v$ is again the prefix coefficient and $\xi$ is free.
The right side follows directly from $Y-W$. For the upper slots use the tests against $T^2,TH$.
The last two equations follow from vanishing of the residues
of the factors divided by $H$. Indeed the odd change in the
scaled octic starts with $t^3(2m+v)x^5$.
All these are linear equations for the odd parts against
**current** even parts, with matrix converging to that displayed
and right-hand errors $o(1)$. Thus when the matrix has full
column rank the odd parts divided by $t^3$ are bounded and the
whole list $(U,V,m,v,\xi)$ must tend to zero. This contradicts
$Y_{41}\ne0$.

The two remaining cases of (6) have precisely this rank 25.
We give the details of the certificates, allowing a complex
scaling of $x$ and monic normalization. This preserves (7) by
scaling $m,v$ with weight three and $\xi$ with weight 43.
In fact for $P'(x)=c^{-24}P(cx),\ Q'(x)=c^{-20}Q(cx)$ take
$U',V'$ with the same respective multipliers and $m',v',\xi'$
with multipliers $c^{-3},c^{-3},c^{-43}$.

* For $i=5,j=1$ take $M_1=z+1$. Use the four highest zero
  coefficients to set the four entries below the leading one
  in $U_5$, then the fifth to determine the constant.
  Writing $V(z)=u_0z+v_0$, the remaining two give
  $256u_0^2+1024u_0v_0+231=0$ and
  $327680y^2+557568y-53361=0$ for $y=u_0^2$.
  The quadratic is irreducible. Modulo 103 the four possible
  $u_0$ are $33,47,56,70$. For each take
  $Q=U_5+x^6 V$ and $P=M_1(U_5-x^6 V)$.
* For $i=4,j=3$ take $M_3=z^3+a z^2+y z+b$. As before solve
  the first five rows for $U_4,V^2$. At $a=0$ the next two
  rows have resultant a nonzero multiple of $y^7$, then force
  $b=0$, impossible. Scale $a$ to one. The resultant in $b$
  gives an irreducible polynomial of degree seven in $y$,
  with $b$ then recovered linearly. The specialization
  $y=77,\ b=126$ modulo 127 has this linear pivot nonzero.
  The possible $V$ are $46,81$, and $M_3$ contains three
  distinct factors $z+j_0$ with $j_0=34,36,58$. Take each
  as the factor of $Q=(z+j_0)(U_4+x^6V)$ and the complementary
  product in $P$.

In the second test, reduction of the degree-seven field may
be made at the stated root since the eliminant is irreducible
and its leading coefficient is a unit there. The further roots
are integral at this place by monicity and all choices were
tested. More explicitly localize the ring generated by $y$
at this modular specialization and invert the linear pivot.
A prime above this maximal ideal in the integral extension
generated by the further roots gives the required reduction.
The same argument applies to the quadratic field.
Full rank at every listed choice therefore suffices in
characteristic zero. The script derives the eliminants,
checks irreducibility and computes these ranks.

In (3), put $c=j^2/2$. The even factors are coprime, so the
first equation of (7) has a unique odd solution of the indicated
degrees, also justifying boundedness. Here write
$\xi=c^2(m+\beta)$ using the quartic limit of §1.
Division gives
$$
 U_{21}=6m+2v+\beta/2,\qquad
 V_7=\tfrac j2(5m+2v-\beta/2).
$$
The upper and residue tests imply $\beta=0$ and $m=0$.
This calculation for (3) also applies with a vanishing scaled
constant by the same linear estimates. It uses no bound on
its rate of vanishing.

## 3. First and mixed changes in the quartic case

Now $P,Q$ are polynomials in $z$. Use descending coefficients
$p_i,q_i$, with degrees six and five in $z$. Write reversed
polynomials $p(w),q(w)$ so that
$$
    q(w)=1+aw+bw^2+dw^3+ew^4+fw^5,\qquad
    pq=1-\lambda w^8-\mu w^9-\gamma w^{10}-\rho w^{11}.              \tag{8}
$$
Thus $p$ is the truncation of $1/q$ through degree six and
$[w^7]\,(1/q)=0$.

For the scaled polynomials before passage to limits, work in
the basis $1,x,x^2,x^3$ over the variable
$z_t=x^4+lt^2 x^2+mt^3 x$. The coefficients converge since
the change is monic triangular. Separate the four components as
$$
 \begin{aligned}
  t^{24} F(x/t)&=P_t(z_t)+t^2 x^2 R_t(z_t)+t^3 x\, \widetilde R_t(z_t)
                                    +t^5 x^3 U_t(z_t),\\
  t^{20} G(x/t)&=Q_t(z_t)+t^2 x^2 S_t(z_t)+t^3 x\, \widetilde S_t(z_t)
                                    +t^5 x^3 V_t(z_t).
 \end{aligned}                                                       \tag{9}
$$
Here $P_t,Q_t\to P,Q$ and the other six polynomials in (9)
are bounded. We prove all stated rates, even at repeated roots.

First ignore the prefactors $t^2,t^3,t^5$. The nonzero-residue
components then tend to zero. In the first two of these components,
the two highest coefficients on each side are $O(t^2)$ and
$O(t^3)$ respectively, by expansion of the high direct basis
$T^2,TH,H^2$. For $G$ the second such coefficient follows from
the product or from the upper tests of the quotient.
For the third component remove the centered entries at 23 and 19,
respectively. Slots 19 and 15 in the first factor and slots 15
and 11 in the second are $O(t^5)$ in the scaled variable.
The last bound uses the product at drop nine since $HX^3$ is
available in the direct basis. Centering removes drop one,
and the remaining splits $2+7,3+6,4+5$ in both orders are
$O(t^5)$ after first using the product at drops six and seven.
The first factor at drop nine uses $T^2,TH$ and the missing next
row of $H^2$. See the [direct check](READOUT-AUDIT-44.md).
For example in the scaled variable
$$
 t^8H(x/t)=z_t^2+t^2ux^2 z_t+t^3vx z_t+
                    t^5 h x^3+t^8 C(x/t).
$$
In products of these expressions reduction by
$x^4=z_t-lt^2x^2-mt^3x$ has the same bounds.
The low constants of the first two components have bounds
$O(t^2),O(t^3)$ by §1, including when the scaled constant
of the full factor is zero.

The scalar factors $P,Q$ have gcd of degree at most three in $z$.
Indeed a repeated nonzero root of their product (4) is controlled
with its multiplicity minus one by
$8\lambda z^3+9\mu z^2+10\gamma z+11\rho$,
using the Euler derivative. If (4) has a zero of order $k$
at zero, this last polynomial uses up $k$ degrees there.
After allowing $\lfloor k/2\rfloor$ in the gcd the bound still holds.
It follows that the map $(U,V)\mapsto QU+PV$ is injective
for the remaining unknown coefficients of each component.
In the third their degrees are at most two and one.
In the first two they are at most three and two with zero
constants. A kernel in these latter degrees would require the
gcd to have degree three and give a common scalar multiple of
the two coprime quotients with opposite signs. Both quotients
cannot have zero constant. This proves injectivity, uniformly
in the form of a positive lower bound for the nearby maps.

The nonconstant components of the scaled product $Y-W$ are
$O(t^2),O(t^3),O(t^5)$ in the order used. This follows from
its first logarithmic drops, or by subtracting $H^4L^3$
from $Y$ and using the missing next entry after drop four.
The lower entries of $W$ have the bounds in §1.
By the preceding linear estimates all six unscaled components
are $O(t^2)$, since the remaining products are quadratic in
quantities tending to zero. Substitution back gives $O(t^3)$
for the $x$ and $x^3$ components. In the $x^3$ component, the
only mixed product of lower order that can enter is the product
of the $x^2$ and $x$ components, now $O(t^5)$.
This proves the bounds in (9).

### 3.1 Two vectors in the same kernel

Use the limit of $R_t,S_t$ for $U=u,\ \theta=\alpha$ and
the limit of $\widetilde R_t,\widetilde S_t$ for
$U=v,\ \theta=\beta$. In each case let $r,s$ be their reversed
polynomials of degrees at most five and four. By (9),
$$
 \begin{aligned}
 r_0=s_0=2U,\qquad r_1=2U p_1,\qquad s_1=2U q_1,\qquad
 r_5=\theta p_5,\qquad s_4=\theta q_4,\\
                 qr+ps=4U-\lambda U w^8-\mu U w^9
                                          -\gamma\theta w^{10}.
 \end{aligned}                                                       \tag{10}
$$
The first two high entries for $F$ are from $T^2,TH$ and
those for $G$ then follow by (8). The two low entries are §1
in the basis using $z_t$. In particular the coefficient at
$w^{10}$ is automatic since $p_5 q_5+p_6 q_4=-\gamma$.

Write
$$
 \psi=(X_1,X_2,\theta-2U,U),\qquad
 D(w)=X_1+X_2 w+(\theta-2U)q_4 w^2-2U q_5w^3 .
$$
Then $s=2Uq+w^2D$ and $r$ through degree five is
$2Up-w^2 p^2 D$. Put $B_i=[w^i]p^2$.
Equating $r_5=\theta p_5$ and setting entries six through
nine to zero gives $M\psi=0$ with five rows indexed by
$i=3,\ldots,7$:
$$
 \left(
 B_i,\ B_{i-1},\ q_4 B_{i-2}+[i=3]p_5,\
 -2q_5 B_{i-3}-2[i=4]p_6-3[i=6]\lambda
                  -3[i=7]\,(\mu+p_1\lambda)
 \right).                                                          \tag{11}
$$
Here brackets on conditions are zero or one. Indeed division
by $q$ adds the correction
$3U(\lambda w^8+(\mu+p_1\lambda)w^9)$ through degree nine.
Denote the two kernel vectors by $\psi_u,\psi_v$.

### 3.2 Five mixed equations

Use polarization. We give a quadratic expression on a single
vector $\psi$. For two vectors its polar will mean half the
value on the sum minus half each separate value.
In these expressions set
$$
 h_*=2\theta(U-\theta),\qquad C_*=2(h_*+U^2).
$$
Their polars give $h$ and $2(h+uv)$ by (5).
Write two polynomials $I,J$ of degrees at most four and three
in $w$. Set
$$
 \begin{array}{ll}
 I_0=J_0=C_*,& I_1=C_* p_1,\quad J_1=C_*q_1,\\
 I_3=2U r_3-(2U^2-h_*)p_3,\qquad&
 J_2=2U s_2-(2U^2-h_*)q_2.
 \end{array}                                                        \tag{12}
$$
Recover $I_2,J_3,I_4$ successively from vanishing of
coefficients $2,3,4$ of
$$
         qI+pJ+2rs+h_*(\lambda w^8+\mu w^9).
$$
Call its five coefficients $5,\ldots,9$ the quadrics $D_i(\psi)$.
Then
$$
                     D_i(\psi_u,\psi_v)=0                           \tag{13}
$$
with the polar convention.

To verify this, take the $x^3$ component of the product in (9)
divided by $t^5$. Its right side, in reversed degree nine, is
$4h+12uv-h(\lambda w^8+\mu w^9)$. The terms come from the
corresponding part of $H^4 L^3-A T-BH$.
The first two entries of each of $I,J$ after polarization are
again forced by the high tests. The remaining displayed entries
of (12) are the residue conditions
$\operatorname{res}(F/H)=\operatorname{res}(G/H)=0$.
For example the $x^3$ term of the scaled quotient by $H$ comes
from the third component divided by $z_t^2$, the two first
components multiplied by $-v/z_t^3,-u/z_t^3$, and the scalar
part multiplied by $(2uv-h)/z_t^4$. Its coefficient at
$z_t^{-1}$ is the residue since $x^3/z_t$ starts with $x^{-1}$.
Only the coefficients in (12) enter. Products producing an
additional $x^4$ reduction cannot affect this limit at order five.
Thus the polars of the constructed $I,J$ represent exactly the
limits of the two final components in (9), proving (13).

## 4. A small exact graded calculation

This section proves $a=b=0$ in (8), including lower-rank kernels
in (11). The exact calculation is in [readout44.py](readout44.py),
with [rational replay](readout44-replay.txt). At most 596 columns
are used in a single reduction.

Use the polynomial ring $\mathbb Q[a,b,d,e,f]$ with weights
$1,2,3,4,5$. Start with ten module generators $Z_{ij}=Z_{ji}$
for $1\le i\le j\le4$, of weights $w_i+w_j$ with
$(w_1,w_2,w_3,w_4)=(2,3,0,0)$.
Take the following 35 homogeneous relations:

* all twenty entries of $M Z$ with $Z$ the symmetric matrix,
* the five quadrics $D_i$ interpreted linearly by replacing
  $\psi_j\psi_k$ by $Z_{jk}$,
* the ten entries $[w^7]\,(1/q)\,Z_{ij}$ for $i\le j$.

At any solution we may evaluate $Z$ at
$(\psi_u\psi_v^{\mathsf T}+\psi_v\psi_u^{\mathsf T})/2$.
This matrix is nonzero. Indeed its evaluation on the form
$h_*-7U^2/11$ gives $h-7uv/11\ne0$.
The rational calculation gives dimensions $12,11,14,10$
in weights $22,23,24,25$ respectively, and
$$
                 a^3:\ \mathcal M_{22}\longrightarrow
                           \mathcal M_{25}\quad\text{is zero},       \tag{14}
$$
where $\mathcal M$ denotes the presented module.
If $a\ne0$, multiply a nonzero evaluated generator by the
power of $a$ bringing it to weight 22, and then by $a^3$.
This contradicts (14).

Here is the implementation of (14). At weight $n$ take the
new generators of that weight and five blocks, one copy of
the quotient at each weight $n-j$ multiplied by the variable
of weight $j$. Skip negative weights. For every pair of
distinct variables of weights $i,j$ add rows identifying
the two orders of multiplication from weight $n-i-j$.
Insert the original relations of weight $n$ by evaluating their
monomials in the earlier multiplication tables and reserving
the final factor for its block. Reduce over the rationals and
record all five block maps into the free columns. This is exact
by induction. Every positive multiple of a lower relation is
already zero in its final block. Every choice of order for a
monomial is identified by adjacent swaps, using the new rows
for the last two factors and the previous tables for earlier
swaps. This also supplies the inverse from the ordinary homogeneous
presentation. The last test multiplies three of the recorded
matrices over the rationals.

If $b\ne0$ scale the weights over the complex numbers to take
$b=1$. Now $[w^7]\,(1/q)=0$ reads $f=d(3/2-e)$.
Take the five maximal minors of $M$, necessarily zero. For
each triple of its rows take the vector of signed $3$-minors
and evaluate all five $D_i$ on it. These too must be zero.
Indeed at rank three the kernel is one-dimensional and both
vectors in (13) are nonzero. At lower rank every such signed
vector is zero. These polynomials in $d,e$ have no common
zero, as follows. At $d=0$ their gcd in $e$ is constant.
Otherwise remove powers of $d$ from the nonzero polynomials
and take the resultants in $d$ of the first against each
of the rest. Their gcd in $e$ is constant. Both gcds are
checked over the rationals.

Finally $a=b=0$ gives $2de=0$ and
$$
        q=1+dw^3+ew^4+fw^5,\qquad
        p=1-dw^3-ew^4-fw^5+d^2w^6 .
$$
At $d=0$ the minor omitting the first row is $-8e^5 f$.
Thus $ef=0$ also. If $e\ne0$, (11) gives
$\theta=U/2$ and hence (5) gives $h=uv/2$, producing (2).
If $e=0$ we obtain (1). For $f\ne0$ the third row gives
$X_1=0$ and the first gives $\theta=0$, whence $h=0$.
This completes the classification.

The [independent matrix check](readout44_check.py) constructs the
first system by solving the product rows successively, and assembles
the mixed terms on separate pairs of input vectors. At weight 25 it
uses the full uncompressed matrix modulo 65521. The resulting
4064 by 2800 matrix has rank 2790 and its row span includes every
one of the 1838 monomials divisible by $a^3$, agreeing with (14).
See the [second replay](readout44-check-replay.txt).
The proof of (14) uses the rational computation.

All scripts use Python with assertions enabled and python-flint.
The [split calculation](readout44_split.py) also uses SymPy.
See its [replay](readout44-split-replay.txt).
The rank calculations concern necessary limit identities, with
the conormal and limiting arguments proved above. No real
density conclusion follows from this classification alone.
