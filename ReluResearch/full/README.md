# Attempts at the unrestricted integer MAX7 multiplier

The target is equality for all real inputs. An integer two-hidden-layer
network for $2M_7$, or an obstruction applying to every such network,
would settle the remaining alternative in Cheng's preprint. These
experiments leave that alternative open. The global chain criterion in
the paper asks whether a specific 48,234-term 3-cycle bounds in the kernel
of the coning map after allowing all lattice directions. The accompanying
archive is named in the paper but was unavailable in the arXiv v1 source
tarball checked here. [Cheng, Sections 6–8](https://arxiv.org/html/2611.27018v1#S6).

## A necessary asymmetry, checked by Lean

Suppose a three-cycle permutes inputs and hidden units, the weight
matrices commute with those permutations, and the output weights are
invariant. On a cycle-invariant integer input where fixed coordinates
are zero, all fixed hidden units have values divisible by three.
Induction works because each nonfixed orbit contributes a multiple of
three to every fixed target unit; ReLU preserves divisibility by three.
On $(1,1,1,0,0,0,0)$ the scalar output is therefore divisible by three.
This excludes $2M_7$ at any depth for the tied architecture. Different
hidden-unit representations of the same symmetric function may break
that symmetry.

There is a stronger obstruction after fixing the first coordinate at zero.
Cycle the remaining six coordinates as two triples simultaneously and
take the alternating sum of the network over the six-dimensional Boolean
cube. Its nonfixed terms have orbit size three, and its four fixed terms
each contribute a multiple of three. Any function missing a coordinate
has alternating sum zero by pairing adjacent vertices. The alternating sum
of $2M_7$ is $-2$. The tied architecture still fails after adding any
finite sum of arbitrary integer-valued corrections, each ignoring at least
one of the six axes. Generic lower-dimensional functions can depend on all
six axes through linear projections, so this statement does not obstruct
all corrections in Cheng's quotient.

From the parent project, run

~~~sh
lake env lean ReluResearch/FullCyclicSymmetry.lean
~~~

The kernel checks Max7.Cyclic.no_two_at_probe and
Max7.Cyclic.corrected_obstruction. Each depends on propext,
Classical.choice, and Quot.sound.

## Exact full-chamber search with asymmetric coefficients

For $m_{ij}(x)=\max(x_i,x_j)$, a seed is the maximum of two sums of
equally many $m_{ij}$. On a complete sorting chamber each sum is a linear
form. Their difference is a linear form in the six nonnegative adjacent
gaps. A mixed-sign gap normal has a wall hitting the chamber interior.
Distinct primitive normals up to sign have distinct walls, so the
coefficient at each wall must cancel in any affine result. Coefficients
are exact integers, including the gcd factor on primitive normalization.
This test covers entire cones and their boundaries.

The search includes all label placements of 57 published seeds and 96
four-/five-edge variants obtained by increasing selected incidences.
Each fully symmetric solution may use *asymmetric* gate coefficients.
For the search, averaging over the order-40 subgroup
$H=\operatorname{AGL}(1,5)\times S_2$ is lossless over the 3-local integers:
40 has a multiplicative inverse there. The computation uses all 126
$H$-inequivalent chambers and up to 126 distinct placements per seed up
to $H$. Repetitions and stabilizers are harmless when summing over this
group.

We also allow arbitrary 3-local linear combinations of all proper
coordinate-subset maxima. These are wall-free inside every sorting
chamber. Each has zero full Boolean Möbius coefficient, whereas $M_7$
has coefficient one. We therefore ask for a linear combination with
every mixed-wall coefficient zero and full Boolean coefficient one.
Over $\mathbb F_3$, the 19,278 columns give rank 7,568 and 323,700
distinct mixed-wall rows. A dual functional with 4,923 nonzero wall
coefficients and Boolean coefficient one annihilates every column. This
proves infeasibility over the 3-local integers for this finite dictionary
with the specified corrections. The modular search and certificate replay
use exact Python/NumPy arithmetic and have not been ported to the Lean
kernel. No lower bound for otherwise unrestricted networks follows.

Run these commands with Python and NumPy from the parent project. The
baseline certificate is read from the pinned upstream revision, with a
SHA-256 content check. Its published rational identity is recovered on all
chambers before the fully symmetric search. The last command verifies
the exported dual by direct pairing without repeating elimination.

~~~sh
python full/cone_search.py --random-count 3000
python full/asymmetric_quotient.py --chambers 126 --extra 96 --stride 9 --cert full/wall_certificate.json
python full/asymmetric_quotient.py --chambers 126 --extra 96 --stride 9 --replay full/wall_certificate.json
~~~

The fully symmetric check additionally tried 876 weighted degree-four/five
extensions and 3,000 seeded random patterns. The modular test excluded
the target for this smaller, tied-coefficient model as well.
[Original rational certificate](https://github.com/kilianar/max-relu-certificates/blob/8eccc53a9ce1111b8abd8b5443864373d9aa1301/certificates/certificate_7_3.json).

## A failed global mixed-volume obstruction

Normalized integer mixed volume yields a candidate additive functional
$P\mapsto V_6(P[3],Q[3])\bmod3$ on Minkowski sums: the cross terms in
the three $P$ slots have coefficients divisible by three. We tried all
linear combinations with $Q$ the 64 coordinate sign changes of the standard
six-simplex. A valid obstruction must vanish on twice the support of every
lattice simplex of dimension at most five; these have integral two-hidden-layer
representations by substituting integer linear forms in the established
$2M_6$ construction. Two is invertible modulo three.

For a signed coordinate $k$-simplex, let $m$ be the number of differing
coordinate signs in its support. Its pairing is
$\sum_{p=\max(0,3-k+m)}^{\min(3,m)}\binom mp$. To see the formula, slice
off the unused coordinates and compute the volume polynomial of
$t\Delta_k+s\,\varepsilon\Delta_k$. In each orthant, $p$ of the $m$
differing coordinates use positive budget $t$, the other $m-p$ use
negative budget $s$, and the $k-m$ common coordinates share the remaining
budget. Integrating the simplex cross sections gives coefficient
$1/(3!(k-3)!)$ for each orthant with $p\le3\le p+k-m$. The sign-changed
coordinate tests for $k=3,4,5$ span 63 dimensions over $\mathbb F_3$,
leaving only the parity character.

For the remaining character, project onto the last-factor space
$\mathbb Z^3$ by the six columns
$(e_1,e_2,e_3,(1,2,3),(0,-3,3),(2,-1,-1))$. Because the first three
columns form the identity, a lattice basis of the kernel together with
the first three coordinate vectors is unimodular. Take $P$ to be the
simplex of a kernel lattice basis. The mixed coefficient
$V_6(P[3],Q[3])$ equals the normalized three-volume of the quotient
image of $Q$: in kernel/quotient coordinates integrate the three-dimensional
fibers of $sQ+tP$ and take their leading $t^3$ coefficient. Exact facet
determinants give parity pairing $2\bmod3$. The tests therefore span all
64 dimensions. This rules out this specific mixed-volume strategy, not
the multiplier two. Run `python full/mixed_character.py` for the exact rank and facet calculations.

Open directions include genuinely different first-layer linear forms and
lower-dimensional corrections under arbitrary integral input
substitutions, as well as a kernel filling in Cheng's unrestricted complex.
The results above have not been independently peer reviewed.
