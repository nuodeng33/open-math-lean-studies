# A sharp degree-six example for proper homogeneous maps of the plane

Let $f:\mathbb R^2\to\mathbb R^2$ be a proper surjective polynomial
map whose two coordinates are homogeneous of the same positive degree
$d$. Identify the target with $\mathbb C$. Use [the stable rule](STABLE-CORE.md)
with this $f$ as the computation. The adaptive error is zero. Test
on the unit sphere of any norm, with the same norm for error.
The equivalent test on its closed ball gives the same errors.

**Result.** Positive single-strategy error under the stable rule
is possible precisely at the angular threshold described below.
The lowest possible degree is **six**. Already at degree six the
Euclidean error can be arbitrarily close to one and two strategies
suffice. Every such strict advantage for a proper homogeneous
surjection can be removed by arbitrarily small coefficient changes
within the proper homogeneous surjections of the same degree.

## 1. The angular criterion

Properness here is equivalent to nonvanishing on the unit circle,
by homogeneity. Write
$$
      f(r\cos\theta,r\sin\theta)
          =r^d a(\theta)e^{i\phi(\theta)},\qquad
            a(\theta)>0,\qquad
      \phi(\theta+2\pi)=\phi(\theta)+2\pi\nu .
$$
The integer $\nu$ is the winding number of the normalized circle
map, with one positive full turn assigned value one.
The lift is real analytic and nonconstant. Its derivative has only
finitely many zeros on a period. Let $\mathcal D$ be the union
of the nonzero rays where the angle has a strict local maximum or
minimum. A stationary point of inflection does not give a ray in
$\mathcal D$. When $\nu=0$ put
$A=\max\phi-\min\phi$ on one period. Surjectivity requires $A\ge2\pi$
in that case.

Let $O_f$ be the locally open points for the full map and $M$
the largest subset on which the restriction is open into the full
target. Then
$$
 O_f=\mathbb R^2\setminus\mathcal D,\qquad
 M=\begin{cases}
       O_f,&\nu\ne0\ \text{or}\ (\nu=0,\ A>2\pi),\\
       O_f\setminus\{0\},&\nu=0,\ A=2\pi .
    \end{cases}                                                     \tag{1}
$$
In the first case $M$ contracts to the origin and its closed output
is the whole plane. In the second case $M=R_f$ and its components
are the open sectors between consecutive extremal rays. Their closed
outputs are cones on the closed arcs swept by the corresponding
monotone pieces of $\phi$. Thus
$$
 W_1^M>0
 \quad\Longleftrightarrow\quad
 \nu=0,\quad A=2\pi,\quad
 \text{every maximal monotone piece has angular variation }<2\pi.
                                                                    \tag{2}
$$
As in STABLE-CORE, a positive $W_1^M$ is unavoidable in every
continuous semialgebraic presentation retaining the input point.

**Proof.** At positive radius the change from $r$ to $r^d a(\theta)$
is locally invertible, so local openness is equivalent to local
openness of the angle. At the origin the image of a ball of radius
$r$ contains the ball of radius $r^d\min a$. Hence the origin
always belongs to $O_f$. The hypothesis of properness matters in
this argument. Only proper homogeneous maps are considered here.

When $\nu\ne0$, the lift crosses a representative of each target
angle. A sign-changing crossing of that real level is locally
open, even if its derivative vanishes. For $\nu=0$ and $A>2\pi$,
each angle has a representative strictly between the minimum and
maximum and the same argument applies. These open rays still cover
all directions, with the same common lower bound on $a$. Hence the
restriction to $O_f$ remains open at zero. Away from zero its local
openness is automatic, since the removed rays are relatively closed
off zero. The set is invariant under shrinking the radius to zero.

At $A=2\pi$ the ray represented by the two extreme levels has no
nonzero preimage in $O_f$. So no open restriction can contain the
origin. All other points of $O_f$ form an open restriction, proving
(1). The component description follows by taking radial coordinates,
and a proper closed arc misses an open set of unit directions.
Closed cones give identical worst errors on the ball and sphere
by homogeneity. This proves (2).

## 2. Lower bound on the degree

Factor the complex binary form $f_1+i f_2$ into $d$ complex linear
forms. Each linear form is invertible as a real linear map into
$\mathbb C$, since it has no nonzero real zero. Its angle is strictly
monotone, gaining $+\pi$ or $-\pi$ on every half-circle, according to
orientation. For instance its angle derivative is the determinant
divided by the squared length of the image of the unit vector.
The angle of the product is the sum of these lifts up to a constant.

Consequently $\nu=0$ implies $d=2m$ with exactly $m$ factors of each
orientation, and the lift is $\pi$-periodic. From a minimum to a
maximum travel forward by strictly less than $\pi$ in the input.
Each positive factor gains strictly less than $\pi$ and the negative
factors lose angle. Therefore $A<m\pi$. In particular no proper
surjection of degree below six can satisfy (2).

## 3. A sextic attaining the threshold

For $\eta>0$ use the homogeneous degree-six map
$$
 \begin{aligned}
  f_1(x,y)&=y^6+10xy^5-2x^2y^4-2x^4y^2-10x^5y+x^6,\\
  f_2(x,y)&=\eta x^2y^2(x^2-y^2).
 \end{aligned}
$$
On the projective chart $t=y/x$ write $f(1,t)=P(t)+i\eta V(t)$,
where $P=t^6+10t^5-2t^4-2t^2-10t+1$ and $V=t^2(1-t^2)$.
The real coordinate equals one on the coordinate unit vectors
and $P(\pm1)=-2$. These are all directions where the imaginary
coordinate vanishes. The map is proper. On both paths from
$t=0$ to $t=\pm\infty$ the lifted angle starts at zero, passes
through $\pi$ at $|t|=1$, and ends at $2\pi$. On the intervening
open subintervals it lies strictly in the corresponding open
half-circle. Thus the full lift is periodic of amplitude $2\pi$,
and the map is onto.

Set $u=t-1/t$. For $t\ne0$ direct differentiation gives
$$
 PV'-P'V=2t^5(u+1)(u^3+4u^2-2u+2).
$$
The cubic has discriminant $-812$, and its unique real root is
less than $-4$. On the positive path the angle therefore has an
interior local maximum followed by an interior local minimum,
both before $t=1$. At that minimum $u=-1$,
$t=(\sqrt5-1)/2$, and $P/V=-10\sqrt5$. Denote this angle by
$\psi\in(\pi/2,\pi)$. The relation
$t^6 f(1,-1/t)=\overline{f(1,t)}$ gives the reflected arcs for
the other path. The longest arcs are exactly
$[\psi,2\pi]$ and $[0,2\pi-\psi]$. The remaining arcs have
length less than $\pi$. Thus (2) holds and these two longest
arcs already cover all directions.

On the Euclidean unit circle a cone whose direction arc has
length $\ell$ has worst distance one for $\ell\le\pi$, and
$\sin((2\pi-\ell)/2)$ otherwise. Indeed the midpoint of the
omitted arc is farthest in angle from both bounding rays, and
the origin is available when the angle to the cone is at least
$\pi/2$. It follows that
$$
      W_2^M=0,\qquad
      W_1^M=\sin(\psi/2)
       =\sqrt{\frac{1+10\sqrt5/\sqrt{500+\eta^2}}{2}} .
$$
In particular $W_1^M\to1$ as $\eta\downarrow0$ through positive
values. The conclusion uses no limiting nonproper map.
Multiplication by $(x^2+y^2)^j$ leaves the circle map unchanged,
giving examples at every even degree at least six.

## 4. A perturbation that removes the advantage

Suppose (2) holds. Pick unit directions $u,v$ at the maximum
and minimum respectively. They represent distinct projective points
since the lift is $\pi$-periodic. Their common output direction
is $e^{i\theta_0}$. For $\epsilon>0$ add to the complex form
$$
 i\epsilon e^{i\theta_0}
     \big(\langle u,x\rangle^2-\langle v,x\rangle^2\big)
                   (x^\top x)^{(d-2)/2}.
$$
For small enough $\epsilon$ the map still has no nonzero zero.
Choose the lift continuously from the original one, possible
by the uniform lower bound for $|f|$ on the circle. At $u$
the angle strictly increases, at $v$ it strictly decreases.
The new amplitude is greater than $2\pi$ while the winding
number stays zero. The new map is onto, and (1) gives
$W_1^M=0$. This concerns the stable minimum over presentations.
It need not make the robustly open locus connected in the
original coordinates.

## 5. A general criterion at the zero computation

More generally take a semialgebraic cone $P$ including zero and a
continuous semialgebraic map $f$ homogeneous of positive degree, with
the target topology relative to $L=\overline{f(P)}$. The maximal open
restriction $M$ obeys
$$
       0\in M \quad\Longleftrightarrow\quad f(M)=L .
$$
If either holds, $M$ is contractible, and one member attains the
adaptive error in the presentation minimum. Indeed dilating any
open restriction by a positive scalar gives another by homogeneity.
Thus $M$ is invariant under positive dilation. When $0\in M$, its
output contains a relative neighborhood of zero and hence all of
$L$. Conversely it even suffices that every **nonzero** point of
$L$ have a lift in $M$. On the compact direction set $L\cap S$
one obtains a uniform bound on the norms of some lifts, by taking
a finite subcover of the images of relatively open bounded pieces
of $M$. Dilation supplies arbitrarily small lifts of all small
nonzero targets. Hence $M\cup\{0\}$ is an open restriction. The
case $L=\{0\}$ is immediate. Contraction is by common scaling.

This identifies the obstruction when the joint cone has directions
that are obtainable only at nonopen points or as limits. It also
explains why mere surjectivity of the original map need not suffice.
In the sextic example every preimage of a nonzero point of the
positive real ray fails the openness test.

## 6. Products and the number of necessary choices

For independent presentations $f_i:P_i\to L_i$ the stable set of
the product map is the product of the stable sets. The product
of open restrictions is open. Conversely, on the projection of
any open restriction of the product, each individual map is open:
pull a relative neighborhood back to that restriction and project
its open image. Maximality in each factor gives the opposite
inclusion. The components and their closed outputs therefore
multiply. The same product rule holds for $R$ by direct testing on
basic neighborhoods.

For $s$ copies of the sextic, keep the same $\eta$. The resulting
map is a homogeneous polynomial on a *single* space of dimension
$2s$, of degree six independently of $s$. Only the two longest
arcs per factor are needed. All other arcs lie inside one of them,
as on the positive path the short arcs lie in $[0,\pi]$ and on
the negative path in $[\pi,2\pi]$. Each of the two long arcs has
a private direction. Consequently precisely $2^s$ closed outputs
are required to cover the space, and already to cover the unit
sphere for **any** norm. This lower bound applies even to
presentations with additional parameters coupling the blocks,
by [STABLE-CORE](STABLE-CORE.md). The product proof supplies an
upper bound only in the original or a minimizing presentation.

For the maximum of block Euclidean norms the optimum worst error
is the single-block $W_1^M$ of §3 for every menu of fewer than
$2^s$ members. Use a missing word and in each block choose the
midpoint of the forbidden arc for the opposite letter. The chosen
letter covers this point and the other letter is at the full
single-block error. Every menu word makes at least one such error.
The single-word upper bound follows by approximating blockwise.

For the $\ell_t$ sum of block norms with $1\le t<\infty$,
[WEIGHTED-CUBE](WEIGHTED-CUBE.md) computes the full error in
terms of a weighted binary covering problem. It also identifies
the corresponding prior results on classical random access codes.
[The symbolic check](check_angular.py) verifies the sextic identities.
Run `python -B check_angular.py` with SymPy. The same
[replay](check-angular.txt) contains small rational tests of the
second and fourth moments in the covering argument.
