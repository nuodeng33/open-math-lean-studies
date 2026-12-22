# A repeated-root section for all seven-gate primitives

Take $n=32,44$ at six and seven products. Let $K_n$ denote the full same-degree real output closure, $K_n^*$ the union of the dominant closed images, and $\mathcal E_n$ the Euclidean worst error on the whole unit sphere. The indices here are degrees. Put
$$
         S_n=X^5\Pi_{n-5},\qquad
         e_n^{[5]}=\max_{P\in S_n,\ \|P\|=1}\operatorname{dist}(P,K_n).
$$
In this test **the approximating polynomial need not have a multiple root**.

**Results.** There are finite constants depending only on the circuit families and degrees such that
$$
       e_n^{[5]}\le \mathcal E_n\le C_n(e_n^{[5]})^{1/(n-3)}.       \tag{1}
$$
If both error definitions use only dominant histories one can double the exponent. In the test for a normalized fixed gap transfer from degree 44 to 32, it suffices to test **seven** arbitrary low coefficients over every regular real A, B or C output, instead of twelve. More precisely, for the right inverse $\mathcal I$ of normalized differentiation in [ONE-WAY-APPELL](ONE-WAY-APPELL.md) the required inclusion is equivalent to
$$
      \mathcal I x+X^5 R\in K_{44}\qquad
          (x\text{ regular monic in A, B or C},\ R\in\Pi_6).       \tag{2}
$$
The degree-32 polynomial may be translated. This is a joint test, allowing all higher programs and all limiting spaces. No argument below establishes (2).

## 1. The odd equation

As in [PLANE-GAPS §2](PLANE-GAPS.md), on the dominant charts at both degrees one can add any centered quartic, centered at the same point as the output. In all coordinates this is the linear shear
$$
       L_v=I+v\frac{4!}{n!}\partial_X^{n-4}
$$
with inverse $L_{-v}$. On a centered monic polynomial it adds $vX^4$ modulo $\Pi_2$. It commutes with translation, and these statements hold on the closures. The operation is only used for $K_n^*$.

Center a monic polynomial $Y$ by translation. Set $f(t)=Y'''(t)/6$ and $g(t)=Y''''(t)/24=f'(t)/4$. In $Y(t+X)-g(t)(t+X)^4$, the quartic disappears, and the cubic disappears exactly when
$$
                  f(t)-t f'(t)=0.                                  \tag{3}
$$
This polynomial has odd degree $n-3$ with fixed nonzero leading coefficient $(4-n)\binom n3$. A real solution always exists. If the centered data are bounded, so are all its real roots by the leading coefficient bound. Delete the remaining quadratic and lower coefficients freely. These operations put every target of exact degree into $S_n$ and are reversible for dominant membership. The inverse shear is applied to the approximant itself, hence it handles perturbations of the leading two coefficients.

## 2. The scale at a worst target

Let $E>0$ be the worst error of the full or dominant list and choose a maximizing unit vector $p$ with $p_n=c>0$. Then $c>E$ by [WORST-ERROR §3](WORST-ERROR.md). By [BOUNDARY-AXES](BOUNDARY-AXES.md),
$|p_{n-1}|\le 2^{66}\sqrt c$. Indeed a larger value gives all the regular degree-drop inequalities since $|p_i|\le1$, $c\le1$ and $n-i\ge2$ for $i\le n-2$.

Form $p(tX)/(ct^n)$ at $t=c^{-1/2}$. All coefficients are bounded and the centering translation is bounded. Apply §1 to get a monic $z\in S_n$ of bounded norm. The operations after dilation have bounded inverse norm modulo $\Pi_2$, even though a deleted quadratic depends on the target. On returning to $p$, an error in degree $i\ge3$ is multiplied by $ct^{n-i}\le c^{-(n-5)/2}$. The bottom three coefficients can be restored exactly. Therefore
$$
           \operatorname{dist}(z,K_n^*)\ge c_0 E c^{(n-5)/2}
                                  \ge c_0 E^{(n-3)/2}.             \tag{4}
$$
Here and below the positive constants are independent of $E$. This proves the dominant version. To pass to the full list one must control distances to the supplementary histories even for targets on the restricted subspace.

## 3. A polynomial detecting the thin histories on the section

Let $T$ be the finite union of the supplementary closures. It is thin and semialgebraic by [SYNTHESIS](SYNTHESIS.md). Every history is stable under affine input changes, scaling and addition of $\Pi_2$. Each $q\in T$ lies on a whole line
$$
              q+s(aX^3+bX^4),\qquad a^2+b^2=1,
$$
in $T$, by the second effective gate and compactness of the direction circle, as in [PLANE-GAPS §1](PLANE-GAPS.md). In the following proof $a,b$ may be different for every $q$.

Suppress $\Pi_2$. There is a nonzero real polynomial $G$ in the coefficients of degrees $3,\ldots,n$ vanishing on $T$. To see this directly, the projection is thin since the three deleted entries were free. Take a finite sign description and multiply its nonconstant defining polynomials. Any point where all were nonzero would have an open neighborhood with constant membership. For $T$ empty the comparison needs no such step.

For a complex target $q$, consider the condition that for some complex projective direction $[a:b]$ one has
$$
            G\big((q+s(aX^3+bX^4))(X+t)\big)\equiv0
                  \quad\text{in }s,t.                              \tag{5}
$$
Here $(X+t)$ denotes substitution. This holds on $T$ and is preserved by the indicated substitution and by motion along the line, also for complex parameters. We claim there is a polynomial $F$ **nonzero on the section as a polynomial** which vanishes on all points of $S_n$ satisfying (5).

First, (5) cannot hold at every point of $S_n$. Write $G$ by total degree in the two low variables $q_3,q_4$, and take its first nonzero homogeneous block. At general $q\in S_n$ that block is nonzero and $q_5\ne0$. If $a\ne0$, the linear parts in $s,t$ of the third and fourth coefficients in (5) are $as,bs+5q_5 t$. They are independent. Substitution cannot kill the first nonzero block because changes in all higher coefficients only affect terms of larger total order. If every such $q$ had (5), its direction would have to be $[0:1]$. Then $G$ would vanish on the translates of every $q+sX^4$ for general $q\in S_n$. These contain an open set, since for $s\ne0$ translation supplies cubic derivative $4s$ and variation of $q,s$ covers degrees four through $n$. This contradicts $G\ne0$.

For completeness, take one $q$ on the section where (5) fails. Extract the coefficients of $s^i t^j$ in (5). They are homogeneous forms in $a,b$ of degree $i$. Multiply each by all monomials needed to bring it to a common positive degree $d$ without changing the common projective zero set. At this $q$ choose a nonzero linear combination, and a second combination avoiding its finitely many projective roots. The determinant of multiplication by the two forms from a pair of degree-$(d-1)$ forms to forms of degree $2d-1$ is nonzero there, by coprimality, and vanishes wherever they have a common projective zero. With the combinations fixed this determinant restricted to the section supplies $F$. One may multiply it by its coefficient conjugate for a real polynomial.

This proves in particular that $S_n\cap T$ has empty relative interior, a fact which does not follow from ambient thinness alone.

## 4. The full distance on a relative ball

A quantitative issue remains. A thin set can be tangent to a test subspace. A ball avoiding $T\cap S_n$ in its relative metric need not give a comparable lower bound for the ambient distance to $T$.

Write $\operatorname{pr}_{\ge5}$ for deletion of rows of degree at most four.

**Claim.** Let $z\in S_n$ have bounded norm and distance at least $\rho$ from the dominant closed union $K_n^*$, where $0<\rho\le1$. There is a bounded real $y\in S_n$ at distance at least $c\rho^2$ from the full closed cone $K_n$. All constants can be chosen uniformly when the bound for $\|z\|$ is fixed. The selected $y$ is not required to lie in the original radius-$\rho$ ball. In particular, this will give
$$
                  \mathcal E_n\le C (e_n^{[5]})^{1/(n-3)} .
$$

### Varying the translation independently of the transverse radius

For $u\in S_n$ and real or complex $t$ put
$$
      \Xi(u,t)=\operatorname{pr}_{\ge5}u(X+t),\qquad
      L=\frac{\gamma\rho}{\max(|z_5|,\sqrt\rho)} ,
$$
where $\gamma>0$ is a sufficiently small fixed constant. On the real product
$$
             \|u-z\|\le\gamma\rho,\qquad |t|\le L                 \tag{4a}
$$
every output has distance at least $c_1\rho$ from $K_n^*$. Indeed $L\le\gamma\sqrt\rho$. Removing rows zero through two is free, and the two remaining deleted coefficients satisfy
$$
       |[X^4]u(X+t)|\le 5|u_5||t|+C|t|^2,\qquad
       |[X^3]u(X+t)|\le C|t|^2.
$$
The total change in these rows is $O(\gamma\rho)$. Translation and its inverse are uniformly bounded on this range, and they preserve the dominant union. This proves the lower bound for small enough $\gamma$.

Let $M$ be the maximum of $|\Xi(u,t)_5|$ in (4a). Then
$$
          M\ge\max(|z_5|,\gamma\rho),\qquad
                       L^2 M\ge c_2\rho^2.                         \tag{4b}
$$
Use $t=0$ for the first bound. If $|z_5|\ge\sqrt\rho$ the product is at least $\gamma^2\rho^2/|z_5|$, and otherwise at least $\gamma^3\rho^2$.

### A point simultaneously avoiding the exceptional polynomial and a small fifth entry

On scaling the product (4a) to unit radii, the polynomials $F\circ\Xi$ and $\Xi_5$ have bounded degrees independent of the parameters. Neither is zero as a polynomial, by $t=0$. Normalize each by its maximum absolute value on the unit real product, so both have norm one. Their product has maximum modulus at least a constant on the half product. This follows by compactness of the two unit spheres in the finite-dimensional polynomial spaces, since a product of nonzero polynomials cannot vanish throughout an open real set. Each factor separately therefore has modulus at least that constant at some **common** real point of the half product. Bounded degree gives a uniform gradient bound on the complex unit product by equivalence of norms. Hence at this $(u,t)$,
$$
 \begin{aligned}
        y&=\Xi(u,t),\qquad |y_5|\ge c_3 M,\qquad |y_6|\le C_3 M/L,\\
        F(\Xi(u',t'))&\ne0
          \quad\text{if }\ \|u'-u\|\le c_4\rho,\quad |t'-t|\le c_4 L
                  \quad\text{over }\mathbb C.                     \tag{4c}
 \end{aligned}
$$
The sixth-entry bound uses $\partial_t\Xi_5=6\Xi_6$ before scaling, so no lower bound on $|z_5|$ independent of $\rho$ is required.

### Complex restoration into this larger product

Suppose $q$ belongs to a supplementary closure and $\|q-y\|\le\delta=\eta\rho^2$ for a sufficiently small uniform $\eta>0$. From (4b) and (4c),
$$
                |q_5|\ge c_5 M,\qquad |q_6|\le C_5 M/L .
$$
Use the supplementary line direction $aX^3+bX^4$, $a^2+b^2=1$, and the complex compatibility polynomial
$$
      U(\tau)=b q'''(\tau)/6-(a+4b\tau)q''''(\tau)/24 .
$$
Its constant is $O(\delta)$. If $|a|\ge c_6 L$, its linear coefficient $-5a q_5$ has modulus at least $c_7 L M$. Otherwise its quadratic coefficient $-10 b q_5-15 a q_6$ has modulus at least $c_7 M$, by choosing $c_6$ small and using the sixth-entry estimate. Expanding the polynomial as its constant times the product of its normalized linear factors gives a complex root with
$$
       |\tau|\le C_8\delta/(LM)\quad\text{or}\quad
       |\tau|\le C_8\sqrt{\delta/M},
$$
respectively. A zero constant or an identically zero polynomial causes no problem. In either case $|\tau|\le c_4 L$ by (4b), making $\eta$ small. One can therefore add a complex multiple of the indicated line before translating by $\tau$ to make the third and fourth entries vanish, since $(a+4b\tau,b)$ is nonzero. Remove degrees zero through two. The resulting point in the complex section must be a zero of $F$ by §3.

But that point is exactly
$$
     \Xi\big(u+\operatorname{pr}_{\ge5}((q-y)(X-t)),\ t+\tau\big).
$$
Indeed neither deleting terms of degree at most four nor the line movement affects entries of degree at least five under any translation. The first argument changes by at most $C_9\delta<c_4\rho$ by uniform boundedness of translation by $-t$. Thus (4c) forbids this zero. The distinction between the two radii is essential here. A perturbation of order $L$ in the translation parameter costs only order $\delta$ in the first argument.

This proves the claim. Applying it to the bounded $z$ of (4) gives $e_n^{[5]}\ge c_{10}\mathcal E_n^{n-3}$ by homogeneity. The argument never treats a complex point as a real attainable output.

If one instead uses the distance to $K_n\cap S_n$ within $S_n$, then the real relative-ball estimate for $F$ by itself supplies a point separated at scale $\rho$, so that the exponent becomes $2/(n-3)$ in this convention. Indeed on an inner half ball take a point maximizing the modulus of $F$. Rescaling and polynomial norm equivalence give a subball of fixed relative radius where $F$ stays nonzero.

## 5. Seven free coefficients

In the notation of [ONE-WAY-APPELL §2](ONE-WAY-APPELL.md), the inclusion of all primitives immediately implies (2). Conversely assume (2). For each real regular monic lower target, take an open set of such targets. The map
$$
         (x,R)\longmapsto \mathcal I x+X^5R
$$
is an affine isomorphism of the monic degree-32 space times $\Pi_6$ onto the monic degree-44 section. Thus (2) holds on relatively open sets. The thin upper images cannot fill any of them by §3 and homogeneity, so all those lifts are in $K_{44}^*$ by closedness. This removes the danger of using a quartic shear on an exceptional program.

Given any monic primitive of a regular lower output, apply §1 at degree 44. Its normalized derivative is merely translated, since every change of degree at most four is killed. The translated derivative retains a regular real lower inverse. Thus the adjusted primitive satisfies (2) and belongs to $K_{44}^*$. Reverse the adjustments there. Closure extends this assertion to every monic member of $K_{32}^*$ and all remainders. The remaining leading coefficients are handled by homogeneity and [BOUNDARY-AXES](BOUNDARY-AXES.md). This proves the claimed equivalence and gives the conditional linear comparison of [ONE-WAY-APPELL §4](ONE-WAY-APPELL.md).

The actual number of lower targets still includes the translation parameter. Equation (3) need not admit a continuous choice of real root. The argument uses no such choice and no boundedness assumption on circuit parameters. At degree 56 several dominant histories allow other quartic slopes, so the use of a common shear here is restricted to degrees 32 and 44.
