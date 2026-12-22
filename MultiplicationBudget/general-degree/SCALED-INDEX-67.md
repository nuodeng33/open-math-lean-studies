# What the moving boundary index can prove about real gaps

Use [BOUNDARY-INDEX-67](BOUNDARY-INDEX-67.md) and [TWO-WAY-READOUT](TWO-WAY-READOUT.md), including their explicit genuine receiving assignments. We give two obstructions to a noncircular comparison and a construction with unlimited trial scales.

* With synchronized centers the original finite tests already satisfy a bound by the common defect **alone**, independently of the sending error. The same is true with all scales allowed in the precise sense below. It remains true if the receiving targets are restricted to the standard angular annulus.
* Fixed compact trials in the ascending direction miss ordinary receivers near the monomial. A corresponding obstruction in the descending direction holds with one natural additional ordinary guard. It works for C and B as well as A.
* Allowing arbitrary trial planes and their tilts, all positive scales and the finite list of possible order statistics removes too much structure. In this version the common defect vanishes **if and only if** the receiving budget has zero error. The proof isolates a single ordinary receiving inverse by a thin ellipsoid in the sending coordinates. It explains why the enlarged test cannot replace a genuine propagation argument by itself.

These are statements about this particular method. They do not settle either full density problem.

## 1. Simultaneous scales at a fixed reference

Keep $s,k,n_s,n_k,m,t,b,h,q$ as in BOUNDARY-INDEX-67. In particular $(t,h)=(24,24)$ in ascent and $(14,36)$ in descent. Use $r>0$ for a dilation parameter and $\delta_r$ for weighted dilation in active coordinates. The logarithmic drops have weights $2,3,5$, and every other coefficient of degree $i$ has weight $n-i$. On the receiving space use
$$
             \rho(y)=\max_j |y_j|^{1/w_j},
$$
where $w_j$ is the indicated weight. Use either the original box, or $\mathcal A=\{1/2<\rho<1\}$. Write $a$ for the receiving triple. Let $B(a,\xi)$ be the sending triple determined by (8) of TWO-WAY-READOUT, and $L_0(a)=B(a,0)$ as in (8) of BOUNDARY-INDEX-67.

In a trial at scale $r$ the receiving target is $\widehat y=\delta_r y$. Use the following rules.

1. The actual sending head is $p^\circ=B(a,\xi)$, with $\xi\in[-1,1]^3$. In constructing the **new** receiving prefix, substitute the effective head $B(\delta_r a,\xi)$ in the formula for $l,e,w$. The real sending inputs and the order in which they are selected still use $B(a,\xi)$. This rule is legitimate because the assigned receiving prefix is built separately in four products.
2. Use the bounded transform (3) there with any fixed $A>0$ in a trial. The real sending orbit may be the $j$th largest $U$ when present, or the largest if the nonempty list is shorter. The possible list lengths are uniformly bounded. Each chosen orbit is locally analytic at ordinary nonempty inputs. The default is as before.
3. Use an orthogonal $Q$, an arbitrary full column rank $h\times t$ matrix $T$, and optionally a real $h\times 3$ matrix $J$. Use the actual sending tail
$$
        \eta=\alpha+T(\zeta-\zeta_0(\widehat y))+J\xi ,
          \qquad \alpha\in[-1,1]^h,\quad |\zeta|\le1 .               \tag{1}
$$
Here $\zeta_0$ is the direction obtained from the default receiving output and the scaled receiving target. If the default vector is zero there is already an exact receiving program.

The unique default ray, when it occurs, still has $\xi=0$. Thus its reference input
$$
                          p_0=(L_0(a),\alpha)                      \tag{2}
$$
is independent of $r,A,T,J,Q,j$ and of the receiving assignment. Use a common guard polynomial $D$ for the finite list of chart and exchange requirements. For each fixed trial, almost every $(y,\alpha)$ is good. To check the incidence argument, first use an independent center $c$ in $\eta=c+T\zeta+J\xi$. In the ray incidence take independent full $p=(p^\circ,\eta)$, $\zeta$ on its sphere, the $b$ pivot entries of $\widehat y$ and $\lambda>0$. Compute the selected orbit, solve uniquely for $\xi$ by the head response and then for $a$ from $B(a,\xi)=p^\circ$. Compute the remaining receiving entries by the inverse of $\psi$ as before. Finally recover $c=\eta-T\zeta-J\xi$. Each of these solves has nonzero pivots. The shift to $\alpha=c+T\zeta_0(\widehat y)$ is a smooth semialgebraic coordinate change where defined. The incidence dimension and projection proof of generic simplicity therefore apply.

If the receiving chart has no inverse at $y$, homogeneity gives the same conclusion at $\widehat y$. The signed boundary law is unchanged:
$$
               \sigma(y,\alpha)=
                    {\bf1}\{p_0\text{ has a real sending orbit}\} . \tag{3}
$$
Let $d(y)$ denote the active distance to the closure of the receiving chart or union of charts used. At any actual ray one has
$$
 \lambda\ \ge\
 c_1 \min(1,r^{n_k-3})\,\min(d(y),1).                              \tag{4}
$$
In fact the head and pivot rows agree with $\widehat y$, and the remaining discrepancy is transformed by $\psi$ followed by an orthogonal matrix. The receiving chart closure is invariant under $\delta_r$ and the smallest dilation singular value is at least $\min(1,r^{n_k-3})$. No lower bound on the spacing of the receiving marks as $r$ varies is used.

Take any fixed nonempty semialgebraic family of such trials, possibly unbounded. Choose one anchor trial. Define $\mathcal D_\ell$ in the interior of the $(y,\alpha)$ domain by requiring that the pair be good for the anchor and that, **for every trial for which the pair is good**, the actual sum be $+1$ and every actual ray satisfy
$$
                       \lambda\ge\ell\min(1,r^{n_k-3}).
$$
One may require goodness for a fixed finite list of anchors. Default vectors equal to zero can be excluded from the simultaneous test. Let $\mathcal R$ be the supremum of $0$ and the $0<\ell<1$ for which $\mathcal D_\ell$ contains an open ball of radius $\ell$. All the tests are semialgebraic by uniform finiteness on the good locus and quantifier elimination. The order of quantifiers here matters. We do not require one point to be good for an unbounded continuum of trials. At a missing receiver (3) and (4) hold whenever a trial is good, with the **same** reference and the **same** loss bound.

## 2. An unconditional receiving bound independent of the sending error

In the two indicated domains one actually has
$$
                       \mathcal E_{n_k}^{(n_k-3)/2}\le C\mathcal R. \tag{5}
$$
Only one small open set of attainable reference targets is needed when using the original box. For the annulus we give a uniform elementary replacement below. In particular a proof of vanishing of this synchronized defect would prove density of the receiving budget without any hypothesis on the other full budget.

**Original box.** Choose a fixed regular sending point at the cubic binomial with zero head and third coefficient $1/2$, using [ALL-LINES](ALL-LINES.md) and dilation. A neighborhood of it is an open set of genuine regular sending outputs with tail strictly inside the center box. Since $L_0(0)=0$, there are balls about zero in $a$ and about the binomial tail in $\alpha$ with their product mapped by (2) into that open set. In the normalization of the positive worst receiving error use the large fixed dilation constant of [BOUNDARY-INDEX-67 §5](BOUNDARY-INDEX-67.md) sufficiently large to put its centered representative inside half this head ball. The receiving distance on a ball of radius
$$
                         R=c_2\mathcal E_{n_k}^{(n_k-3)/2}
$$
is at least $R$, with the product of this ball and a center ball of the same radius still in the chosen region after shrinking $c_2$. In that product remove the nongood sets of the fixed anchors by polynomial avoidance as in the proof of (15) there. There is a subball of radius $c_3R$ of good pairs. Throughout it all reference targets are attained. Equations (3) and (4) give (5). The sending error has not been used.

**Annulus.** Use a normalized worst point sufficiently small in weighted radius, then dilate out to $\rho=11/20$. This does not decrease its active distance since the chart closures are dilation invariant. The level $\rho=11/20$ is compact and has a fixed positive distance from the complement of $1/2<\rho<3/5$. It suffices to prove that over every $a$ with $|a_i|\le(3/5)^i$ for $i=2,3,5$ there is a real regular sending image with head $L_0(a)$ and tail in the open unit cube. Compactness and openness will then give a uniform product neighborhood, with center allowed to depend on $a$.

Write $p^\circ=L_0(a)$, $j=2s-1$ and use
$$
 U=p_2/j,\quad V=p_3/j,\quad w=(p_5+jUV)/s,\qquad
 H=X^8+UX^6+VX^5+wX^3,\quad L=X^4+UX^2+VX .
$$
The real sending polynomial $H^s L^{s-1}$ has triple $p^\circ$. It comes from C for $s=3$, and from the two marks $P=(HL)^2,Q=(HL)(HL+H)$ with spacing one and no further shifts for $s=4$. Every nonhead entry has magnitude less than one. Indeed putting $R=3/5$, upper bounds on $|U|,|V|,|w|$ are $u=dR^2,v=dR^3,z=eR^5$ with
$$
 \begin{array}{c|cc}
 (s,k)&d&e\\\hline
 (3,4)&2/15&13/45\\
 (4,3)&3/14&73/168 .
 \end{array}
$$
This follows directly from (8) of BOUNDARY-INDEX-67. Every nonhead entry uses at least two nonleading factors. Their total absolute contribution is at most
$$
       (1+u+v+z)^s(1+u+v)^{s-1}-1-j(u+v)-sz< 3/5
$$
in both cases by substitution.

At each fixed sending head the regular locus in this ordered chart is dense in its parameter fiber. To see this, the three head entries are independent coordinates in place of the two quartic entries and $H_3$. For the seven-product chart work with positive spacing, using the shift sums to solve that entry. A regular point at zero head is provided by the cubic axis of [ALL-LINES](ALL-LINES.md). Every sufficiently small head has a regular point by openness. A dilation of the sending chart therefore supplies a regular point at every fixed head, with unrestricted tail. The rational chart determinant on the remaining parameter fiber cannot be identically zero. This fiber is an open part of an affine space in the indicated coordinates. Thus the displayed small-tail construction can be perturbed within the same head to a regular point still strictly inside the tail cube. The perturbed target need not yet be ordinary for $D$.

This proves the required existence of a regular image at each head. A finite subcover by smaller product neighborhoods gives the uniform radius required in the original-box argument. Repeating it proves (5) on the annulus. The proof applies as well to fixed finite synchronized trials of the original kind on that annulus.

## 3. Compact trials and false positives

Here consider original fixed choices with $r=1$ and inputs $y(\tau)=\delta_\tau y^*$ for a fixed ordinary receiving target $y^*$. The same reasoning works uniformly for a compact family of positive trial scales and bounded data with $A$ away from zero. Choose $y^*$ with a real regular inverse, off the branch, pole and all additional proper guard images. Its ordered inverses are finite in the receiving chart and every inverse over $y(\tau)$ is a dilation of one of those over $y^*$. In particular take $U=H_6\ne0$ at all these inverses. For A use the actual $H_A$ of [BOUNDARY-INDEX-67 §7](BOUNDARY-INDEX-67.md), whose sixth and fifth coefficients are still $U',V'$.

* In ascent all assigned mark spacings have a uniform positive lower bound on compact sending inputs, by (3) of BOUNDARY-INDEX-67 and the map $v\mapsto v+\sqrt{1+v^2}$. A true spacing over $y(\tau)$ has the form $\tau^4\omega$ from the finite inverse list. Thus no zero of (4) there can occur for all sufficiently small $\tau>0$.
* In descent to A use the same argument with $K_{T_A}>0$. Its dilation weight is four.
* In descent to **all** three charts the following alternative suffices. Let $V=H_5$ of the sending seven-product inverse. Pick a polynomial relation
$$
                   g_0(p)+g_1(p)V+\cdots+g_d(p)V^d=0
$$
with $g_0$ nonzero as a polynomial, obtained by clearing denominators in the minimal polynomial of $V$ on the generically finite sending chart. The identity holds on that chart by rational identity. Use the legitimate extra guard $g_0\mid D$. At a hypothetical receiving root one would have $|U'|\asymp\tau^2$, $V'=O(\tau^3)$. Thus the default is impossible and $|D|\ge c\tau^2$ by compression. Undoing first the $\xi_2$ transform gives $\bar V=O(\tau^3)$. Since $A|\bar V|/|D|=O(\tau)$, undoing (3) then gives the actual sending $V=O(\tau^3)$, with no bound assumed on other sending parameters. All $g_i$ are bounded on the compact trial input box, so $|g_0(p)|=O(\tau^3)$ and hence $|D(p)|=O(\tau^3)$, a contradiction. This last reasoning is stated for the indicated guard. Merely knowing that a smaller polynomial cuts out the exceptional locus does not justify the same order estimate.

At the opposite end $\tau\to\infty$, all directions are obstructed by the fixed bound $|U'|\le2$ at a zero and the nonzero $\tau^2 U$ of each ordered receiving inverse. This argument applies even if the actual sending boxes are unbounded.

For the small end with synchronized centers one can choose the reference in the regular sending cubic neighborhood of §2. The bottom maps have no zero and remain zero-free locally, by compactness and continuity for each fixed trial. By the boundary degree proof their actual counts are all $+1$ at all nearby good pairs. The simultaneous defect for any finite list of such trials is positive on **attainable** receiver targets. To get a uniform positive ray length on a small neighborhood, use the positive minimum of the bottom response norms on the compact trial domains, which persists after shrinking the neighborhood. For unrelated centers without synchronization, the degree proof by itself gives $+1$ only for those trials whose individual ordinary reference is attainable.

Allowing all $r$ in §1 removes this specific argument from the small end but does not guarantee that the enlarged test is sharp. For example in ascent fix a compact range of actual sending inputs in (1) and take one sufficiently large $A$ with all $r>0$. All assigned $U'$ have magnitude $O(1/A)$ uniformly in $r$. Any ordinary receiving inverse at scale $r$ on a small compact ordinary neighborhood with $|U|$ bounded below would require $r^2=O(1/A)$. Its mark spacing would be $O(A^{-2})$ while the assigned spacing tends uniformly to one. Hence even the entire dilation family of this choice misses those inverses.

## 4. An unrestricted family recovers the receiving problem

Take all $r,A>0$, all $T,J$ in §1, $Q=I$, and the finite list of ranks of ordinary real sending orbits, with the stated fallback. Use the ascending assignment there, or all three descending assignments. Include a single common ordinary polynomial $D$. Then
$$
                  \boxed{\quad \mathcal R=0
                         \quad\Longleftrightarrow\quad
                         \mathcal E_{n_k}=0 .\quad}                \tag{6}
$$
The nontrivial direction here is that if the receiving error vanishes then the common defect must vanish. To prove this, we show that in every open set of pairs whose receiving targets are ordinarily attainable one can find a trial with a single simple bottom zero and another trial with no bottom zero. At nearby good pairs their actual counts differ. Equivalently, the rich trial family can be trained on an already existing receiving inverse. This proof of (6) does not give a way to produce the first such inverse on a vacant open set.

### 4.1. Remove the restriction to the trial plane

For the moment use independent variables $(\xi,\eta)$ in $[-1,1]^3\times\mathbb R^h$ with actual sending input $(B(a,\xi),\eta)$. Take the bottom equations $F=0$ of [BOUNDARY-INDEX-67 §2](BOUNDARY-INDEX-67.md), with the two heads of §1 above. Let $\mathcal S_y$ be this unrestricted zero set at fixed $r,A$, receiving chart and rank choice. It is closed in this domain by the uniform limit at $D=0$. The first three faces cannot contain zeros.

For generic $y$ the default has no bottom zero, because that would impose the $t$ additional nonhead target entries at $\xi=0$. In particular every zero is then at an ordinary input with an actual selected orbit. For fixed positive $r,A$ almost every $y$ has the property that $\mathcal S_y$ is either empty or a smooth semialgebraic set of dimension $h-t$, with the bottom derivative onto. Indeed remove $\zeta,\lambda$ from the incidence in §1, take independent full $p$ and the $b$ pivot entries, and use the same formulas with the remaining scaled rows set equal to the computed outputs. This solves all $3+t$ equations with nonzero pivots on the total incidence. Its dimension is $3+h+b=m+h-t$. Apply Sard's theorem to its target projection as in §1. This holds for the finite choices of rank simultaneously.

In addition, for an ordinary receiving $y$ the possible $\xi$ at a zero are **finite**. They are $((\widehat H)_6/2,(\widehat H)_5/2,0)$ from the finite receiving inverse list, with $\widehat H=H_A$ for A. Thus each component of $\mathcal S_y$ has constant $\xi$. This property will let the tilt in (1) eliminate collisions of the tail projections.

### 4.2. A lift of a given ordinary inverse to some rank

Let $y$ range in a nonempty open set admitting a regular receiving branch. Choose $r>0$ small and fixed so that on a smaller open set its scaled coefficients $U',V'$ have absolute value below $\sqrt2$. The head response prescribes $\xi=(U'/2,V'/2,0)$ and hence the required values before the $\xi$ transform:
$$
            \bar U=\frac{U'}{\sqrt{1-\xi_1^2U'^2}},\qquad
            \bar V=\frac{V'}{\sqrt{1-\xi_2^2V'^2}} .               \tag{7}
$$
First allow $A=0$ just for the local calculation at ordinary points, so the $D$ transform is the identity. All other required reassigned entries can be read from the receiving branch.

In ascent use **sending B**. Order the two receiving marks by their twentieth coefficients and order their factors locally. The four lists of shifts determine the first sixteen suffix numbers, inverting the spacing transform by $v=(\omega-1/\omega)/2$. Use the three retained entries in $I$ for the last three. The five octic entries include (7). This gives all $24$ sending nonhead parameters of B, together with the actual sending head $B(a,\xi)$.

In descent use the seven-product chart. For receiving C the required smaller mark shifts are its two ordered fifth-product shifts. For B and A use the lists $\beta,\gamma,\tau$ of [BOUNDARY-INDEX-67 §7](BOUNDARY-INDEX-67.md). In B these are read directly from $M,P_0,I$. In A choose the sign with $K_{T_A}>0$ by the terminal exchange, invert its positive transform, and read the two entries of $L_A$ and the indicated entries of $M,K$. The inverse of the four-number code for the smaller mark is smooth on either prescribed sign of $j_1$ and exists for every real code. In each case the required positive spacing in the sending chart is obtained by inverting $\omega-1/\omega$. These choices give the five octic entries, eight smaller-mark entries and one spacing. There remain seven independent shifts of the larger mark and fifteen terminal and readout entries. These $22$ parameters are free.

Here and below the independent output head coordinates are interchanged with actual quartic and octic coefficients by the formulas in the reference. For receiving A this involves solving for $\phi$ and $(H_A)_3$ with both original quartic entries retained, as explicitly done in [BOUNDARY-INDEX-67 §7](BOUNDARY-INDEX-67.md). Passing from the ordinary A terminal coordinates to $(C,K,w')$ of that section is a smooth local change: equalize the constants by opposite shifts, absorbing the resulting correction into the old readout, then take their half-sum and half-difference. Thus no new restriction on an ordinary receiving inverse was introduced.

We check that the chosen sending input can be ordinary. On a regular receiving branch the variables consisting of
$$
     a,\quad U',V',H_4,H_2,H_1,\quad
     \text{the reassigned suffix lists},\quad
     \text{the } b \text{ pivot entries}
$$
are local coordinates. Their dimensions are $3+5+19+12=39$ and $3+5+9+10=27$. This follows from the explicit nonzero pivot solves in the references. The change from $a,U',V'$ to $B(a,\xi),\bar U,\bar V$ is locally invertible by triangularity of $B$ at fixed $\xi$ and the positive derivatives in (7). The suffix inversions just used are local diffeomorphisms. Hence in ascent, dropping the pivot entries gives an open set in sending B parameter space. In descent, dropping the pivots and allowing the remaining $22$ free entries likewise gives an open set in the ordered seven-product sending space. Their chart maps are dominant. The sending parameters can therefore be chosen off $D(f)=0$, and the desired orbit has some ordinary rank $j$.

Keep this choice and the local inverse branch. For small **positive** $A$ the required reassigned entries can still be recovered. At fixed sending head and fixed unused sending parameters the map on the remaining parameter list is entrywise (3) of BOUNDARY-INDEX-67 with the common factor $D(f)$. Its derivative in the list variables at $A=0$ is the identity, since $D(f)$ is nonzero there. The implicit function theorem applies, and the real rank stays fixed. This supplies an open set of receiving targets whose unrestricted bottom problem has a zero at fixed $r,A,j$. Perturb within it to the generic setting of §4.1, keeping the chosen target inside any prescribed initial open set.

### 4.3. A single transverse bottom zero

Fix such a generic $y$ and a selected point $(\xi_*,\eta_*)\in\mathcal S_y$. Put $d=h-t$, so $d=0$ or $22$. For each of the finitely many $\xi$ values, the set of tails in $\mathcal S_y$ over that value is a closed smooth $d$-dimensional submanifold of $\mathbb R^h$ if nonempty. Translate each by $-J\xi$. For generic $J$ no other translated component contains
$$
                          v_*=\eta_*-J\xi_* .
$$
Indeed components with the same $\xi$ are unchanged relative to the chosen point. For different $\xi$, the vector $J(\xi-\xi_*)$ ranges over all of $\mathbb R^h$, and the excluded set has dimension $d<h$. Let $S$ be the union after translation. It is closed and smooth near $v_*$. Write $L$ for its tangent space there.

Inside any given open center box choose $\alpha$ so that the entire line through $\alpha,v_*$ meets $S$ only at $v_*$ and its direction is not in $L$. The disallowed centers are contained in the affine tangent and the cone of lines from $v_*$ through the other points of $S$. Their dimensions are at most $d$ and $d+1$, both less than $h$. In particular $\alpha\notin S$. Choose a $t$-plane of directions $P$ containing $v_*-\alpha$ and complementary to $L$. Then the affine plane $\alpha+P$ meets $S$ transversely at $v_*$, with no other intersection in a neighborhood there.

The trial ellipsoid $\alpha+T(\overline B^t-\zeta_0)$ can now be made to contain $v_*$ in its relative interior and to meet $S$ nowhere else. Map $-\zeta_0$ to $v_*-\alpha$ and the orthogonal complement of $\zeta_0$ to short independent axes in $P$ perpendicular to that vector. The ellipsoid is centered at $v_*$ and tends to the segment $[\alpha,2v_*-\alpha]$. Away from the transverse neighborhood that compact segment has positive distance from $S$. This gives the assertion for sufficiently short axes. Use this $T$ in (1). Its plane captures exactly one unrestricted bottom zero. The zero is simple for the square trial derivative: the unrestricted derivative is onto and its kernel is the tangent to $\mathcal S_y$, where the $\xi$ component vanishes. The trial tangent is complementary to that kernel by construction of $P$.

A second trial, keeping all other data the same but taking $T$ of small norm and full column rank, has **no** bottom zero because $\alpha\notin S$. For these two fixed trials the conclusions persist in an open neighborhood of $(y,\alpha)$. This follows from the local implicit function theorem at the simple zero and compactness of the trial domains away from it, using continuity of the compressed assignment. At good pairs there, the boundary degree calculation gives
$$
    \sigma={\bf1}\{p_0\text{ has a real sending orbit}\}
                         -(-1)^q\deg(F,\mathcal M,0).
$$
The two degrees are $\pm1$ and $0$, so the counts differ. Such good pairs are dense in this neighborhood. This construction applies inside any initial product of open receiving and center sets admitting a regular receiving branch, with the trial parameters selected after choosing that branch.

If the full receiving error is zero, the regular images of its dominant charts are dense by the polynomial avoidance argument in [SEVEN-COMPETITION §1](SEVEN-COMPETITION.md). In descent use all three receiving charts. Thus no open ball of pairs can pass the simultaneous condition of §1. This proves $\mathcal R=0$ and finishes (6) in view of (5).

## 5. Scope

The finite-list small-scale obstruction and the equivalence for a very large family do different work. In the first, the trial coefficients are too constrained to detect an existing regular inverse at certain attainable targets. In the second, the allowed choices can single out a regular inverse once it is given. For a smaller family such as dilation alone, the necessity of common index $+1$ on a gap remains a test. Even for it, (5) shows that success on the specified full box or annulus would imply receiving density independently of the sending error. For genuinely conditional propagation one would need to tie the reference to sending targets whose regular attainability cannot already be ensured by the cubic image, the small-tail reference construction, or a comparable argument.

## 6. Ordinary cubical shells and countable lists

The preceding removal of the sending error also applies to the shell of [INDEX-SCALE §3](INDEX-SCALE.md)
$$
                   \eta/2<\|y\|_\infty<2\eta,\qquad 0<\eta<1/4 .
$$
At the normalized level $\|y\|_\infty=\eta$ all three head entries are bounded by $1/4$. In the construction of §2 use $|U|,|V|\le d$, $|w|\le e$ with
$$
 \begin{array}{c|cc}
 (s,k)&d&e\\\hline
 (3,4)&1/30&187/2880\\
 (4,3)&3/56&241/2688 .
 \end{array}
$$
Indeed $d=(s-1)/(4(k-1)(2s-1))$ and $e=(s/(4k)+1/(16k(k-1)^2)+(2s-1)d^2)/s$. Then
$$
                   (1+2d+e)^s(1+2d)^{s-1}-1-2(2s-1)d-se<7/10
$$
by direct rational substitution. As above take a regular sending target at that head in the open tail cube. Compactness supplies uniform product neighborhoods over the compact head set. These neighborhoods can extend a fixed amount outside the set at its boundary by using the regular inverse at that head. Consequently the almost-everywhere radius of INDEX-SCALE gives (5) with a constant independent of the finite or countable list. No anchor avoidance is needed with the almost-everywhere convention. Arbitrary invertible $Q$ are permitted by using $\lambda/s_{\min}(Q)$ as in that note, and one includes the dilation factor of (4) when using the varying receiving scales.

For the converse in §4, a countable list already suffices. Use all rational full-column-rank $T$, rational $J$, $Q=I$, every allowed rank and receiving assignment, and positive $r,A$ from the sequences $1,1/2,1/3,\ldots$ independently. In §4.2 one can take $r$ from this sequence and subsequently take $A$ from it as well. In §4.3 the persistence of the single simple bottom root and of the empty bottom holds with respect to the two matrices also. Thus rational perturbations of those matrices suffice. The chosen two trials then give a disagreement at almost every pair in a smaller nonempty open set. This contradicts an almost-everywhere requirement throughout any proposed ball. Hence (6) applies to that explicit countable list on the cubical shell with the almost-everywhere convention as well.

## 7. The full family detects the receiving cone by itself

For the countable list of §6 define $J$ to be the set of receiving
targets in the indicated open region with different signed counts
in some two trials at a common center good for those trials.
Use all three assignments when receiving at 32.

Every point of $J$ has a genuine receiving program, by (3).
Conversely every open subset of the region containing a regular
image point of a receiving chart meets $J$. Indeed the two
different counts constructed in §4.3 persist on good pairs
in a neighborhood, including after rational approximation as
in §6. Good pairs there have full measure for those two trials.
In fact the centers can be required in any prescribed open
subbox. It follows that the relative closure of $J$ is precisely
the restriction to this open region of the closed union of the
dominant receiving charts. Regular images are dense in the
closure of each chart, since the derivative determinant in its
ordered source is nonzero on a dense open set.

In particular there is also an upper bound in the reverse
direction for the large family of §4 or the countable version
with the almost-everywhere convention. Write $n=n_k$. Then
$$
                c\,\mathcal E_n^{(n-3)/2}
                      \le\mathcal R\le C\,\mathcal E_n .             \tag{8}
$$
For the upper bound, take any ball of radius $\ell$ supplying
the defining tests for $\mathcal R$. Its receiving projection
misses the regular receiving images. Otherwise take an open
product subbox inside the ball containing a regular receiving
value and use the count disagreement of §4.3. For the continuum
version also require the fixed anchors good off a null set.
Thus its center has active distance at least $\ell$ from the
closed dominant union. All these centers are in a bounded box.
[TWO-WAY-READOUT §1](TWO-WAY-READOUT.md) bounds this distance above by $C\mathcal E_n$.
Take the supremum. The lower bound is (5).

[Exact rational tail bounds](scaled_index_67.py) · [Replay](scaled-index-replay.txt). These checks verify the numerical inequalities in §§2 and 6. The index and dimension arguments are classical.
