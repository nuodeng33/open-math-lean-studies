# Where the common leading term at seven stops working

Use the 35-variable chart of [NINTH-44](NINTH-44.md) **at**
$\gamma=D_2=D_3=D_4=D_5=0$, with $m\ne0$. This note concerns
the limiting inverse. Physical targets can have other regular
programs or require further rescaling.

For any fixed real $\mu,A,B,C$ write $Y_i$ for slot $i$ of
$F^0G+r_0T+s_0H$, and $K_i$ for slots $38,37,35$ of
$T^2G-[40]\big(T^2G\big)G^2$. These are rows of the limit map.
At this scale put $F=F^0$. The slot degree uses $4i+j$ for
$Z^iU^j$ with the relation $U^4=\mu Z+AU^2+BU+C$.

**Obstruction.** There is no nonsingular inverse if
$$
 K_{38}=K_{37}=K_{35}=0,\qquad
 Y_{36}=Y_{34}=Y_{33}=Y_{31}=Y_{30}=Y_{29}=Y_{27}=0 .           \tag{1}
$$
This includes every limit $Z^j+zU^3$ with $2\le j\le8$ and
arbitrary real $z$. It also covers all choices of pure coefficients
through degree eight and all changes to slots below 27. The
statement applies even when $\mu\ne0$ and to both signs of $B$.
There is no assumption on the fourth-product denominator.

## 1. Four triangular rows

Use $\delta=d_1-d_2$, $\Delta r=r_1-r_2$, $\Delta u=u_1-u_2$,
$\Delta l=l_1-l_2$, with the order in (3) of NINTH-44.
Since $G$ is monic at slot 20 and misses slot 19, successive
vanishing of $Y_{36},Y_{34},Y_{33},Y_{31}$ is equivalent to
successive vanishing of $F_{16},F_{14},F_{13},F_{11}$.
Indeed $F$ has no slot 15 and after the first three vanish
the slot 12 term has no partner at 19.

The first three coefficients are
$$
 F_{16}=m(\delta+\Delta r),\qquad
 F_{14}=m(2h\delta-h\Delta r/3+\Delta u),\qquad
 F_{13}=m(2v\delta-v\Delta r/3+\Delta l).
$$
They fix the difference of the second factors,
$$
                 R_1-R_2=-\delta(Z+7hU^2/3+7vU/3).             \tag{2}
$$
Then $F_{11}=77m\delta hv/9$.

If $\delta=0$, both arms have the same right factor $H+R_2$.
The entire map depends on $S_1,S_2,m,t$ only through
$m(S_1-S_2)$ and $tS_1+(1-t)S_2$ on this locus. Holding these
fixed and varying $m,t$ gives a smooth two-dimensional family
through the given point. This follows by recovering the two
$S_i$ linearly at each new $m,t$. The Jacobian is singular.

For $\delta\ne0$ the fourth equation forces $hv=0$. The first
three equations have invertible derivative in the three right
factor differences. At $h=v=0$ the fourth has zero derivative
on that graph, which already forces singularity. A regular
solution would therefore have exactly one of $h,v$ zero.

## 2. The compulsory value of slot 27

First let $h=0$ and $v\ne0$. Then (2) gives $u_1=u_2=u$.
Direct multiplication gives
$$
 \begin{aligned}
 K_{38}&=3b_1+u-2v^2/3,\\
 K_{35}&=3k+b_1v-uv+8v^3/27,\\
 Y_{30}&=F_{10},\qquad Y_{27}=F_7+2vF_{10}/3,\\
 F_7-vF_{10}&=-m\delta(16v^3+12vb_1+9k)/9 .
 \end{aligned}
$$
Using the first two zero rows gives
$$
               Y_{27}-5vY_{30}/3=-154m\delta v^3/81,
$$
contradicting (1).

Now let $v=0$ and $h\ne0$. Put $l=l_1=l_2$. This time
$$
 \begin{aligned}
 K_{37}&=3j_1+l-2Bh^2/3,\\
 K_{35}&=3k+j_1h-lh+8Bh^3/27,\\
 Y_{29}&=F_9,\qquad Y_{27}=F_7+2hF_9/3,\\
 F_7-hF_9&=-m\delta(16Bh^3+12hj_1+9k)/9 .
 \end{aligned}
$$
Consequently
$$
                Y_{27}-5hY_{29}/3=-154m\delta Bh^3/81 .
$$
When $B\ne0$ this contradicts (1). At $B=0$ the same relation
forces a row dependence. The first four equations solve smoothly
for the three differences in (2) and $v$, since $m\delta h\ne0$.
Then $K_{37}=K_{35}=0$ solve successively for $j_1,k$.
On this smooth six-equation locus the identity
$Y_{27}=5hY_{29}/3$ holds throughout. Its differential at
$Y_{29}=0$ makes the two indicated rows dependent modulo those
six, without any independence assumption on $Y_{29}$. This
exhausts the cases.

The [symbolic verification](ninth44_obstruction.py) expands both
products, reduces powers of $U$ in descending order, and checks
the identities with all four table parameters symbolic. Run
`python -B ninth44_obstruction.py` with SymPy and assertions
enabled. See the [replay](ninth44-obstruction-replay.txt).

The zero leading scalar here loses information when the pure
coefficient in slot 36 also vanishes. The obstruction rules out
direct regular lifting with these three divided rows. It does
not decide real density at any of the remaining centers.
