# No invariant linear weighting that separates real positivity

Use [COLLISION](COLLISION.md) and its notation. Consider the real points of the **unlabelled** complex inverse over a general real centered target of degree 44. These are the orbits on which conjugation acts setwise, allowing exchanges of both inputs and positions. The four types are
$$
 ++,\qquad +-,\qquad --,\qquad C .
$$
In the first three types the two product positions are real and the signs indicate real or conjugate input pairs in either order. In $C$ the positions are nonreal conjugates. Only $++$ gives genuine real programs.

**Theorem.** In the vector of mod-two counts by type, the differences between general real targets span the full three-dimensional even-sum subspace. The only invariant linear weighting is total parity or zero. More strongly, the differences of the **signed integer** count vectors generate a subgroup containing the entire integer sum-zero lattice. Thus any invariant linear weighting of the signed counts must give identical weight to all four types. This does not assert invariance of the total signed count, or the nonvanishing of any actual count.

Each of these four changes occurs by varying only the cubic, with all other target coefficients fixed along the crossing:
$$
 ++\longleftrightarrow C,\qquad --\longleftrightarrow C,\qquad
 ++\longleftrightarrow +-,\qquad +-\longleftrightarrow --.
$$
The two indicated signed entries change by opposite units and the others by zero. The first and second crossings use the same irreducible complex wall with different real data. The third and fourth do also.

## 1. Signed counts

Use the polar coordinates of CUBIC-LINE, determinant in the printed parameter order and output degree order. The sign for a real unlabelled orbit is the sign of the **complex** determinant there. This determinant is real. Indeed on $\kappa\ne0$ after locally choosing a square root, exchanges act in the polar chart by the four substitutions at the start of [COLLISION](COLLISION.md). Each has complex determinant one (the four-dimensional blocks give even permutation parity and cancel all powers of the square root). The complex coefficient determinant is therefore identical at all representatives and fixed by conjugation.

For the compact parts of each crossing this really is an oriented degree. Remove repeated-input points, whose complex image has dimension at most 39. On distinct positions and distinct inputs the ordered chart modulo all exchanges is a smooth complex manifold, with conjugation and a nowhere-zero holomorphic top form descending from polar coordinate volume. One may equivalently pull the form back to ordered coordinates using $t=(\ell_1-\ell_2)/4$. This change is locally invertible at $t\ne0$, and the form is real under conjugation. On the fixed real locus it restricts to a real nonvanishing volume since the fixed tangent space complexifies to the complex tangent space. The real locus is smooth, as can also be seen by fixing an ordering locally and composing conjugation with the unique needed permutation. Each discrete type is locally constant there. So the sign above computes the ordinary determinant sign with respect to this volume.

When all escapes have been isolated into one local crossing and the remaining solutions are uniformly compact in the ordered chart, the same holds on this quotient. We choose a general point of the indicated wall, away from the closure of the images of repeated inputs. Thus on the remaining part no repeated input can be approached in a bounded family either. The oriented degree argument of COLLISION §3 applies on the remaining part **separately for each type**, since the real locus is partitioned there into open and closed pieces. This permits arbitrary ordinary finite critical competitors. Reducing the resulting signed counts modulo two yields the ordinary parities.

## 2. The collision wall

COLLISION §§1–4 exclude all other escapes over a general point of this wall even over the complexes. On the polar hyperplane $\kappa=0$, take every parameter real except that $N,K$ are either both real or both purely imaginary. Both sets are Zariski dense in the complex hyperplane. The second set also maps to real outputs because $N^2,K^2,NK$ are real. We may choose general points of either set and the local inverse stays in the same real form, by uniqueness under the corresponding conjugation (in the second case negate $N,K$ too).

At $\kappa>0$ the positions are real and the pairs have respective half-differences $N\pm\sqrt{\kappa}K$. This gives $++$ or $--$ respectively. At $\kappa<0$ the positions are conjugate, giving $C$ in both cases. For $\kappa\ne0$ a single unlabelled orbit results from the local inverse, since every escape tends to it after exchanges as proved in COLLISION, and both positions split from the same mark. Its determinant varies continuously and remains real and nonzero on both sides, so these are unit transfers with the same sign on both sides before subtraction.

## 3. An input escaping in the direction $X$

Keep the same prefix and the lists $V=(T,H,X^4,X^2,X,1)$ and $U=(H,X^4,X^2,X)$, with $T=HL$. Use the CUBIC-LINE parameters through $z_{18}$ for $M,R,N$ and the prefix. Write
$$
 K=z_{19}H+z_{20}X^4+z_{21}X^2,\qquad
 t=z_{22}\ne0,\qquad \lambda=2t,\qquad \tau=z_{23}.
$$
Following the boundary used in [BLOCK-COMPENSATION](BLOCK-COMPENSATION.md), take
$$
 \begin{aligned}
 B_1&=M^2-2XK-\tau K^2,& B_2&=(M+tR)^2-N^2,\\
 F&=B_1+z_{24}(B_2-B_1)+[z_{25:31}]_V,&
 G&=(B_2-B_1)/\lambda+[z_{31:37}]_V,\\
 Y&=FG+[z_{37:43}]_V .
 \end{aligned}
$$
For $\tau\ne0$, $B_1$ represents the first product modulo $V$ with half-difference $X/\sqrt{\tau}+\sqrt{\tau}K$. This is valid since $X^2\in V$. At $\tau=0$ the two positions are still distinct, with spacing $\lambda$.

The image closure of $\tau=0$ is an irreducible hypersurface $D_X$. The map is regular in differential at a general such parameter, including the transverse cubic direction. In this chart the modular tests in §4 give **all** the ruling uniqueness hypotheses of COLLISION §1 using inverse $\tau$ in place of inverse $\kappa$. All six readouts and separate shifts of $F,G$ by $V$ still vary freely on the wall, and the top three relations still hold. The proof of COLLISION §2 applies verbatim to this wall. In particular every ordered escaping sequence over a general point of $D_X$ has the prescribed finite limits of $H,L,F,G$. The same projective graph contains this hypersurface among its limiting targets because the first half-difference is unbounded as $\tau\to0$.

It remains to determine the markings. Use the relative position $s=\ell+\lambda z_{24}$, so the two positions are $0,\lambda$. Write $q$ for the square map on coordinates $H,L,X^2,X$ with six entries as in MARKED-CURVE (1). At the wall the square-test vector is
$$
 D(s)=D_0+(s/\lambda)(4q(N)-D_0)+s(s-\lambda)q(R),\qquad
 D_0=(0,0,8a,0,8b,8c),
$$
where $K=aH+bL+cX^2+dX$. Indeed $D_0$ records $8XK$ modulo $V$, the quadratic coefficient is $q(R)$, and the second mark gives $4q(N)$. The necessary quintics have degree five and gcd exactly $s(s-\lambda)$ at a general point by §4. At $0$ the third entry $8a$ is nonzero and the first entry vanishes, so no finite square lift is possible there. At $\lambda$ the guards $p,\Delta$ are nonzero.

For every ordered escaping sequence both positions are roots of both quintics. They remain bounded, and after ordering they tend respectively to $0,\lambda$ in the indicated relative coordinate. Indeed the limiting common roots are simple in at least one polynomial each, so two distinct roots cannot approach the same one. The second input difference is recovered up to sign as before. To treat the first, write its actual half-difference as
$$
 A H+B L+C X^2+D X .
$$
Its square coordinates tend to $D_0/4$. In particular $A\to0$, $AD\to a\ne0$, and $2AC\to0$. Therefore $|D|\to\infty$ and $C/D\to0$. In the last three rows of the square formula write the structure constants as $u_0,v_0,h$ (the constants $U,V_1,W$ of PENCIL-44). We have $h\ne0$. The conditions
$$
 2BD-v_0 B^2=O(1),\qquad 2CD-hB^2=O(1)
$$
imply $B/D\to0$ by dividing the last equality by $D^2$, then $B=O(1/D)$ by the first equality, and $C=O(1/D)$ by the last. Hence
$$
 AD\to a,\qquad BD\to b,\qquad CD\to c.
$$
On changing from $L$ to $X^4$ coordinates, let $D'$ be the resulting $X$ coordinate, so $D'/D\to1$. Recover the boundary chart by
$$
 \tau'=(D')^{-2},\qquad
 K'=D'\big(AH+B L+C X^2+D X-D'X\big).
$$
Because the first three products $AD,BD,CD$ have the limits just found, $K'$ converges to $K$ on converting back to the $X^4$ coordinates and using its prescribed zero $X$ coefficient. The scalar $\tau'$ tends to zero. All means and remaining coefficients converge by linear reduction as in COLLISION §3. Thus every ordered escape is this one up to exchange.

For real targets choose the remaining parameters real and $N$ real or purely imaginary; both choices give Zariski-dense real forms of the complex wall. The recovered $\tau$ is real and changes sign transversely. In the first case this transfers $++$ to $+-$, in the second $+-$ to $--$. The polar determinant on this orbit has the same sign on both sides. To check it, in ordered coordinates the transformation of the first half-difference from the three coefficients of $K$ and $\tau$ has determinant $(\sqrt\tau)^3(-1/(2\tau^{3/2}))=-1/2$ in the indicated order. The means, second half-difference, position and old-space readouts make triangular changes with nonvanishing determinant factors depending only on $t\ne0$ and constants. In particular the old shift by $X^2/\tau$ changes no diagonal readout coefficients. The remaining factors in the volume transformation are units across the wall. The determinant of the boundary coefficient map is nonzero there, proving the signed transfer.

The four edge differences generate the full sum-zero lattice since their graph on four vertices is connected. The total ordinary count modulo two is fixed by the generic complex degree of the quotient map, as nonreal points occur in conjugate pairs. This proves the theorem.

## 4. Reproducible finite checks

Run `python -B collision_walls.py` in this directory. The [interpolation check](collision_walls.py) and an [independent formal series check](collision_series.py) agree. [Replay](collision-replay.txt). The seed and modulus are as in COLLISION §4. The chart coordinates are given in §3 above. Along a linear variation the output times $\lambda$ has degree at most eleven, since $M,M+tR,N,K$ have degree at most two and $B_1,B_2$ at most five. Interpolate this numerator with twelve values for the derivatives. For a quadratic variation twenty-three values suffice. Divide the resulting series by $\lambda$ to the required order before taking inverse derivatives.

* The determinant of the full coefficient map is 869. The inverse $\tau$ gradient in direction $X^3$ is 655. The fourth-space determinant is 294, the terminal rank 14.
* The conic tuple of COLLISION is $(675,889,80,70)$ with $af-bc=346$. Its two inverse derivative forms at $q=1$ have ascending coefficients $(560,528,125,882,688)$ and $(83,398,725,867,28,29,489)$, gcd $p-2$.
* $h=367$, $p(\lambda)=169$, $\Delta(0)=217$, $\Delta(\lambda)=95$, $8a=563$. Both quintics have degree five and their gcd is $s^2+526s=s(s-\lambda)$. The known common factors follow by direct substitution at both marks. The residual coprimality and all nonzero minors lift to characteristic zero by the same argument as in COLLISION.
