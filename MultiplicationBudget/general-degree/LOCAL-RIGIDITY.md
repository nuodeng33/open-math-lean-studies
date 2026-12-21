# A local rigidity law at the algebraic boundary

All logarithms have base two. Use the field points of
[ROBUST-GROWTH](ROBUST-GROWTH.md) with $n\to\infty$ irredundant gates,
positive output degree r and $r+1$ algebraically independent output
coefficients. Put
$$
 t=\log n,\qquad K=n/t,\qquad E=n^2+4n+1-r.
$$
Assume only the leading-order bound
$$
                        E\le (1+o(1))nK.                           \tag{1}
$$
This includes independent-output points associated with either extremal
degree $d_{\rm alg}(m)$ or $d_{\mathbb R}(m)$. In that case the lower
bound from GENERAL-TAPERED and $n\le m$, $r\le n^2+4n+1$ imply $n/m\to1$
and (1). Here the statements concern the **original** point and original
order of the gates. There is no assumption on intermediate degrees.

Write $a_j\ge b_j$ for the two actual input degrees, $z_j$ for the new
pivot degree, $c_j$ for the raw parameter deficit and $h_j(d)$ for the
number of old pivots strictly above d. Define
$$
           y_j=\log z_j,\qquad u_j=c_j/(2K).
$$
The new pivots are distinct. The assertions below are for a uniformly
sampled gate i. Probability and convergence in probability refer only
to this choice.

**Theorem.** The phase $u_i$ tends in law to the uniform distribution
on $[0,1]$. The two input degrees and their ranks satisfy
$$
 \frac{a_i}{z_i},\ \frac{b_i}{z_i}\ \xrightarrow{\Pr}\ \frac12 ,
 \qquad
 \frac{h_i(a_i)}K-u_i,\ \frac{h_i(b_i)}K-u_i
                  \ \xrightarrow{\Pr}\ 0.                        \tag{2}
$$
For each fixed positive integer H the following holds. Partition the
nearby gates into the sets
$$
 C_d(i)=\{j:|y_j-y_i-d|\le 1/8\},\qquad -H\le d\le H .
$$
Then $|C_d(i)|/K\to1$ in probability. All but $o_{\Pr}(K)$ gates in the
range $|y_j-y_i|\le H+1/2$ belong to these sets. Within $C_d(i)$ write
$q_j$ for the number of earlier gates of the same set, starting at zero.
Uniformly for these finitely many d, the proportion of j in the set for
which any of
$$
 \left|y_j-y_i-d\right|,\qquad
 \left|u_j-q_j/K\right|,\qquad
 \left|(j-i)/K-d-q_j/K+u_i\right|                                  \tag{3}
$$
exceeds any fixed positive tolerance tends to zero in probability.
Here a quantity is $o_{\Pr}(K)$ if its quotient by K tends to zero in
probability.

Thus the scaled local pattern has a simple description. For every
continuous test function f with compact support in $\mathbb R^3$,
$$
 \frac1K\sum_j f\!\left(y_j-y_i,\frac{j-i}{K},u_j\right)
    -\sum_{d\in\mathbb Z}\int_0^1 f(d,d+s-u_i,s)\,ds
                         \ \xrightarrow{\Pr}\ 0.                 \tag{4}
$$
In particular almost every gate takes its two inputs at essentially
half its new pivot degree. The limiting local pattern consists of bands
with degree ratios close to two and widths close to K, ordered by
creation time. The costs within each band increase from zero to
approximately $2K$ in the sense of (3).

## 1. Almost optimal support for the original pivots

There are subsets I of the original gates with $|I|=n-o(n)$, all satisfying
$z_i>a_i$, such that for some numbers $R_n\to\infty$,
$$
 A=\bigcup_{i\in I}[y_i-R_n,y_i+R_n],
                \qquad |A|\le(1+o(1))t .                           \tag{5}
$$
Vertical bars denote length for measurable sets on the log axis.
The large neighborhoods here prevent the loss of information on the
two sides of a gap.

To prove (5), fix any $R>3$ and $0<\epsilon<1/10$.
In the original prefix of length $p=\lfloor(1-\epsilon)n\rfloor$ discard
the gates with $z_i\le a_i$. There are at most $\sqrt{2E}=o(n)$ of
these by ENERGY §1. On the remaining ordered list of degrees, sorted
by magnitude, perform the grouping of SHIFT-DISPERSION §1. Take the
first $\lfloor\epsilon n\rfloor$ entries as the low group. Given a
completed group whose maximum is M, set aside all remaining entries
at most $2^B M$ and take the next $\lfloor n/t\rfloor$ as a new group.
Aim for $\lceil(1+\epsilon)t/B\rceil$ new groups. The fixed integer B
is chosen sufficiently large depending on $\epsilon,R$.

Success for infinitely many n would contradict PROB-PACK. Indeed,
SHIFT-DISPERSION §§2–3 use only the sizes and separation of these
groups. For sufficiently large fixed B they give a distribution on
the **original** positive pivots with maximum atom $O_\epsilon(1/n)$
and, after $C\log n$ independent draws, maximum atom at most
$n^{-2-\eta}$ for fixed $\eta>0$ and C. The constants can also depend
on B. These are the hypotheses of PROB-PACK at the indicated cut,
since $E=O(n^2/t)$ and the output degree is $O(n^2)$.

Consequently the grouping fails. The entries set aside form a set
of at least
$$
          (1-2\epsilon-(1+\epsilon)/B-o(1))n
$$
old pivot labels, accounting for the low group and all completed or
partial other groups. Their R-neighborhoods lie in the union of at most
$\lceil(1+\epsilon)t/B\rceil$ intervals of length $B+2R$.
Taking $B$ sufficiently large relative to $R/\epsilon$, and then
taking a diagonal sequence of $R\to\infty$ and $\epsilon\downarrow0$,
proves (5). In this argument (5) states existence of subsets of the
original list. PROB-PACK uses specializations only to exclude a
successful grouping.

## 2. Flatness, slack, and typical neighborhoods

Let G be all gates with $z_i>a_i$, and for $i\in G$ use the densities
of ENERGY and COST-STABILITY,
$$
 x_i=\log(z_i/a_i)\in(0,1],\qquad
 \rho_i=\tfrac12\left({\bf1}_{(y_i-2+x_i,y_i]}
                       +{\bf1}_{(y_i-x_i,y_i]}\right).
$$
Set $F=\sum_{i\in G}\rho_i$, $F_I=\sum_{i\in I}\rho_i$, and
$E_{ij}=\int \rho_i\rho_j$ on G. Then
$$
 (1-o(1))nK\le |I|^2/|A|\le \int F_I^2\le\int F^2
                          \le n+\sum_{i\in G}c_i\le n+E.           \tag{6}
$$
Thus $|A|\sim t$, $E\sim nK$, and
$$
 \int(F_I-K{\bf1}_A)^2=o(nK),\qquad
 \int(F-F_I)^2=o(nK),\qquad \sum_{i\notin G}c_i=o(nK).
$$
The first estimate follows by expanding the square and the second
uses $F\ge F_I\ge0$. Since $c_i\ge i$ for every exceptional gate,
their number is $o(\sqrt{nK})$. For these gates only, attach artificial
unit densities $\widetilde\rho_i={\bf1}_{(y_i-1,y_i]}$, using
$\widetilde\rho_i=\rho_i$ for the others. Then
$\widetilde F=\sum_i\widetilde\rho_i$ also satisfies
$$
             \|\widetilde F-K{\bf1}_A\|_2=o(\sqrt{nK}).             \tag{7}
$$
The artificial densities are used only for local counting.

For $i\in G$ write
$$
 S_i=c_i-2\sum_{j<i,\ j\in G} E_{ij}\ge0 .
$$
By (6), $\sum_{i\in G} S_i=o(nK)$. More specifically $S_i$ bounds the
sum of the nonnegative slacks of the singletons and pairs of ENERGY
at these gates. Here the density used for an old pivot outside G, or
the initial pivot 1, is zero. The possible extra charge in $c_i$
over the required zeros and forced coordinates only increases the slack.

Apply COST-STABILITY to I with its original $c_i$, support A, and K as
above. The parameter there tends to zero by (5)–(6). We obtain the
claimed distribution of $u_i$ since the omitted proportion tends to
zero. Its §2 also gives
$$
                   \sum_{i\in G}\min(x_i,1-x_i)=o(n).              \tag{8}
$$
The contribution of $G\setminus I$ to this last sum is $o(n)$.

Two local estimates will be useful. For every fixed $H>0$, at a random i
we have
$$
     \int_{-H}^H\left|\frac{\widetilde F(y_i+u)}K-1\right|\,du
                                           \ \longrightarrow\ 0     \tag{9}
$$
in probability, and also with F in place of $\widetilde F$. Indeed,
it suffices to average over I, where the windows lie in A for large n.
The function $W_H(s)=\#\{j:|y_j-s|\le H\}$ is bounded by
$\int_{s-H-2}^{s+H}\widetilde F(w)\,dw$. Thus its $L^2$ norm is
$O_H(\sqrt{nK})$ by Cauchy or the convolution inequality. Use Cauchy
against the error in (7) and divide by $nK$.

Second, for **every** deterministic exceptional set $B$ of $o(n)$ gates
chosen independently of the random center i,
$$
                    \#\{j\in B:|y_j-y_i|\le H\}=o_{\Pr}(K).         \tag{10}
$$
Indeed, sum first over $j\in B$ and bound its number of neighbors by
$\int_{y_j-H-2}^{y_j+H}\widetilde F$. The contribution of $K{\bf1}_A$
is at most $(2H+2)K|B|$, and the multiplier on the remaining error is
bounded by $W_{H+2}$ in the integral. Use (7) once more.

## 3. The strongly unbalanced shape is negligible

A gate $i\in G$ with $x_i\le1/32$ has $z_i-a_i<z_i/32$. Consider a gate
$j\in G$ with old or future pivot $w=z_j\in[z_i/32,z_i/4]$.
Their densities are disjoint. Every such pair consumes at least an
absolute positive constant of slack, with bounded multiplicity.

* If $j<i$, then $w>z_i-a_i$ and $w<a_i$. The pivot either pays
  at least one by itself or belongs to a pair with the higher old pivot
  $a_i+w>z_i$. In the latter case the total charge is two. For any
  partner density $\rho$ the overlap satisfies
  $2\int\rho_i\rho\le 1+x_i$ by writing $\rho_i$ as its half-height
  part and an additional half on an interval of length $x_i$.
  Thus the slack is at least $1-x_i$.
* If $i<j$, the old pivot $z_i$ exceeds $2z_j$, hence cannot be the
  upper member of a collision pair at j, and it is not a lower member.
  It pays two units with no overlap.

These estimates charge at most twice to each accounting part of a
later gate, since a part has at most two old pivots. The number of
the indicated pairs is therefore $o(nK)$. On the other hand (9) for F
shows that for all but $o(n)$ choices of i,
$\int_{y_i-5}^{y_i-4} F\ge K/2$. Each contributing density has endpoint
between $y_i-5$ and $y_i-2$, using the width bound two.
Each density has integral one. Thus there are at least $K/2$
possible j for every such i. It follows that $\#\{i\in G:x_i\le1/32\}
=o(n)$. Together with (8) this proves $x_i\to1$ in probability.
Since $z_i-a_i\le b_i\le a_i$, the degree part of (2) follows.
In particular the position $b_i$ of the smaller factor is also
close to $z_i/2$ even when $z_i<a_i+b_i$.

## 4. Inversions and distances strictly between zero and one

Choose a sequence $\epsilon_n\downarrow0$ slowly enough that the gates
in the set
$$
                       G'=\{i\in G:x_i\ge1-\epsilon_n\}
$$
number $n-o(n)$. For any fixed $0<\eta<1/2$, the number of pairs
$j<i$ in $G'$ satisfying either condition
$$
             y_j-y_i\ge\eta,\qquad
             \eta\le y_i-y_j\le1-\eta                              \tag{11}
$$
is $o(nK)$.
Indeed $z_j>a_i$ in either case for large n and hence this old pivot
pays two. The overlap of the two densities is at most
$(1-|y_i-y_j|)_++2\epsilon_n$, by replacing each by its unit interval
and using their $L^1$ errors. Any partner at gate i has pivot at most
$a_i$. The integral of $\rho_i$ to the left of $\log a_i$ is
$1-x_i$, so this partner can add at most $\epsilon_n$ to the overlap.
Thus the slack of the part containing $z_j$ is at least
$2\eta-6\epsilon_n$. Distinct $j$ charged at a fixed i use distinct parts.

We also have
$$
 \#\{(j,i):j<i,\ y_j-y_i\ge\eta\}=o(nK)                              \tag{12}
$$
over **all** indices. To justify this extension, for any fixed H,
(10) holds in the averaged form with mean $o(K)$. Hence the pairs
within distance H involving indices outside $G'$ number $o(nK)$.
If $y_j-y_i>3$, a later gate $i\in G$ pays two units
of slack on this earlier pivot as in §3, whether or not $j\in G$.
For $i\notin G$ the number of earlier positions is at most $c_i$,
and their sum over these exceptional i is $o(nK)$ by (6).
The same extension to all pairs with distance in $[\eta,1-\eta]$
uses only the bounded-distance argument.

## 5. The local degree measure

We give details of the limiting argument. For a center i write
$$
            \mathcal M_i=\frac1K\sum_{j=1}^n\delta_{y_j-y_i}.
$$
For fixed H, its mass on $[-H,H]$ is at most
$K^{-1}\int_{y_i-H-2}^{y_i+H}\widetilde F=O_{\Pr}(1)$ by (9).
Equations (9), (10) for $G'^c$, and (11) extended to all indices imply
that in probability
$$
 \mathcal M_i \ \longrightarrow\ \sum_{d\in\mathbb Z}\delta_d
               \quad\text{against continuous compactly supported tests}.       \tag{13}
$$

To see this directly, pass to sequences of centers where the estimates
hold with errors tending to zero for every integer H and for every
$\eta=1/j$, $j\ge3$. Such estimates may be imposed on a proportion
$1-o(1)$ of the centers by a diagonal argument, using the pair counts
and Markov's inequality. It suffices to prove the limit along any such
sequence, since a positive proportion violating a fixed test would
contain such a sequence. Local boundedness gives a vaguely converging
subsequence, with locally finite limit $\mathcal M$. By (11) and its
extension, the limit measure vanishes on $(-1,0)\cup(0,1)$.
Write $I_0={\bf1}_{(-1,0]}$. On every bounded interval, the $L^1$
difference between $\mathcal M_i*I_0$ and
$\widetilde F(y_i+\cdot)/K$ there tends to zero. Use (10) for $G'^c$
and the error at most $\epsilon_n$ in each remaining density in the
slightly larger window. Thus
$$
                         \mathcal M*I_0=1
$$
as distributions, by (9). Passage to the limit follows by integrating
against a test function, since convolution of that function with the
reflected $I_0$ is continuous with compact support. Differentiating this
identity in distributions gives invariance of $\mathcal M$ under
translation by one. Its vanishing between 0 and 1 forces support on
the integers, and the convolution gives unit mass at each integer.
All subsequential limits agree, proving (13).

In particular (13) gives the counts and the first assertion of (3).
One may use intervals with endpoints outside the integers since those
boundaries carry zero limit mass.

## 6. Costs, input ranks and time

Apply the preceding local argument first at the uniformly chosen center i.
The total overlap of its density with all earlier ones differs from the
number of earlier members of $C_0(i)$ by $o_{\Pr}(K)$. Indeed, restrict
to distance two, discard the $o_{\Pr}(K)$ exceptional neighbors by
(10), and replace the other overlaps by $(1-|y_j-y_i|)_+$ with
uniformly vanishing error. The absolute discrepancy between that function and the indicator
of $[-1/8,1/8]$ vanishes at every integer. Its integral against the
empirical local measure therefore tends to zero by (13).
Since $\sum S_i=o(nK)$,
$$
          u_i-\frac{\#\{j<i:j\in C_0(i)\}}K\to0
                           \quad\text{in probability}.               \tag{14}
$$
With probability tending to one, all these earlier pivots exceed $a_i$,
as $x_i\to1$. The inequalities
$$
    c_i\ge h_i(a_i)+h_i(b_i),\qquad h_i(b_i)\ge h_i(a_i)
$$
then give the rest of (2). In particular the additional losses
$c_i-h_i(a_i)-h_i(b_i)$ are $o_{\Pr}(K)$.

For the time assertions fix H. Use (10) to impose (14) and the following
bound at all but $o_{\Pr}(K)$ neighboring labels, as well as at i:
$$
 \#\{l<j:y_l\ge y_j+1/32\}
       +\#\{l>j:y_l\le y_j-1/32\}=o_{\Pr}(K).                       \tag{15}
$$
For a random j this follows from (12). More precisely choose a sequence
of tolerances decreasing slowly to zero so that the total number of
indices failing either estimate is $o(n)$, and use (10) for that set.
By (13), up to $o_{\Pr}(K)$ terms in the fixed window, the degree
positions in each $C_d(i)$ are within $1/100$ of $y_i+d$.
For such j the set $C_0(j)$ differs from $C_d(i)$ in only
$o_{\Pr}(K)$ positions, uniformly for $|d|\le H$, since the possible
symmetric difference lies in fixed neighborhoods of the two noninteger
endpoints. Thus $u_j=q_j/K+o_{\Pr}(1)$ for all but the stated exceptional
positions, giving the second assertion of (3).

For $d>0$, all but $o_{\Pr}(K)$ members of $C_d(i)$ follow i by (15).
For a typical such j, count indices in $[i,j)$ chronologically.
Up to $o_{\Pr}(K)$ positions these are the part of $C_0(i)$ at or
after i, all of $C_1(i),\ldots,C_{d-1}(i)$, and the part of $C_d(i)$
before j. In fact the indices from these sets that could be on the
wrong side of i or j are bounded by (15) at those two centers.
The same bound excludes intervening positions below $y_i-1/8$
or above $y_i+d+1/8$. The remaining gaps between sets have
$o_{\Pr}(K)$ labels by (13). Hence
$$
           (j-i)/K=1-u_i+(d-1)+q_j/K+o_{\Pr}(1).
$$
For $d<0$ count $[j,i)$ in the same way, obtaining
$(i-j)/K=1-q_j/K+(-d-1)+u_i+o_{\Pr}(1)$.
When $d=0$, the positions between the two indices outside $C_0(i)$
are bounded by (15) at the endpoints, so their time difference agrees
with the difference of their ranks there up to $o_{\Pr}(K)$.
This proves (3). Riemann sums in the chronological rank give (4).

## 7. Deterministic displacements in gate time

For every bounded deterministic sequence of real numbers $r_n$, put
$j=i+\lfloor r_nK\rfloor$. This index is in the program with probability
$1-o(1)$. We have the stronger pointwise displacement conclusion
$$
     y_j-y_i-\lfloor u_i+r_n\rfloor\to0,\qquad
     u_j-\{u_i+r_n\}\to0
                         \quad\text{in probability},                \tag{16}
$$
where braces denote fractional part. These conclusions hold jointly
for any fixed finite number of such sequences. For example, a time
shift by $\lfloor K\rfloor$ typically doubles the pivot degree up to
a factor tending to one and preserves the normalized cost phase.

For a proof fix $0<\alpha<1/4$. We may omit the cases
$\{u_i+r_n\}\notin[\alpha,1-\alpha]$ at a probability cost at most
$2\alpha+o(1)$ by the uniform limiting law of $u_i$.
This estimate holds for moving $r_n$ by passing to converging subsequences
of the shifts modulo one. Put $d=\lfloor u_i+r_n\rfloor$ and
$s=\{u_i+r_n\}$. The relevant d belong to a fixed finite range with
probability tending to one. By (3), in $C_d(i)$ a number
$(s+o_{\Pr}(1))K$ of positions precede j. Indeed the members have
chronological positions up to errors $o_{\Pr}(K)$ at the ranks
$i+K(d-u_i)+q$, except for $o_{\Pr}(K)$ members. Bracketing
$\lfloor r_n K\rfloor$ between ranks within a fixed small tolerance
and then decreasing that tolerance gives the count uniformly in s.

The shifted index j itself satisfies (12) in the form of $o_{\Pr}(K)$
incident inversions at every fixed positive threshold, since a fixed
integer shift of a uniform index is uniform away from omitted endpoints.
For any fixed small $\delta>0$, there are at least $\alpha K/2$ indices
on each side of j in $C_d(i)$ within $\delta$ of log position $y_i+d$,
except with probability tending to zero on the retained cases. Thus
if $|y_j-y_i-d|>2\delta$, one side gives too many inversions at j.
This proves the degree statement by taking $\delta,\alpha$ arbitrarily
small. As in §6, $C_0(j)$ and $C_d(i)$ then differ in $o_{\Pr}(K)$
positions, so (14) applied at j gives the phase statement.

## 8. What can be selected at a typical actual gate

For a typical gate i, keep the actual prefix through $i-1$.
There are at most $c_i-h_i(a_i)-h_i(b_i)=o_{\Pr}(K)$ extra exclusions
inside the spaces of the two prescribed input caps. More precisely,
in the projective locus of PROB-PACK the two-line image over this prefix
is contained in
$\mathbb P(V_{i-1}\cap P_{a_i})\times\mathbb P(V_{i-1}\cap P_{b_i})$.
Its dimension is at least $2i-c_i$. Thus a first projection and each
of the fibers over it have combined codimension budget
$c_i-h_i(a_i)-h_i(b_i)$, using a maximal component. By the projective
pivot argument one may choose all but that many first pivots inside
the first space and then all but that many second pivots in the second.
By (2) and (14), only $o_{\Pr}(K)$ of the earlier members of the preceding
degree band $C_{-1}(i)$ can exceed either cap. By (15), only $o_{\Pr}(K)$
of the band can occur later than i. Consequently almost every
ordered pair from that band can be chosen as the two input degrees,
with a lift to the complete data. This is a one-step statement at
the prescribed prefix. Later actual degrees in a chosen lift may change.

The theorem controls fixed neighborhoods around typical gates. It gives
no estimate of order $o(K^2)$ for extreme initial or terminal portions.
In particular it does not by itself identify the bounded remainder in
the denominator of the deficit.
