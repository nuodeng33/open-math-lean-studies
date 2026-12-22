# A sharp error bound including the infinite parameter of the B pair

## 1. The corrected pair

Use the notation in [PAIR-CHARTS](PAIR-CHARTS.md). For a centered
monic pair $G,D$ as there, put
$$
                   \rho=\operatorname{res}(D^2/G).
$$
Add $\rho$ to $G_{15}$ to set the head residual to zero, since
this entry enters the residue linearly with coefficient $-1$.
Now use the polynomial coordinates of (1)–(5) in that note.
We measure $j_B$ on the **uncorrected** pair and use the
corrected coordinates for the polynomial calculation below.
The letter $\eta$ here denotes an error residual.

## 2. Compact parameter and all real limits

Use $p^2+q^2=1$ with $b=p/q$. Take the column $x$ and the
polynomial $y(b)$ given by (7) of PAIR-CHARTS and set
$$
                  Y=-q^3 y(p/q).
$$
This is polynomial, with $Y=p^3(u,v,2uv)$ at $q=0$.
By the complete finite and infinite tests of that note, the exact
closure criterion at zero head residual is existence on this
circle of
$$
      q r+p h=0,\qquad q s+p\omega_3=0,\qquad x\wedge Y=0.          \tag{1}
$$

## 3. A uniform square-root estimate

Use the coordinates after the correction in §1 and let
$$
 \eta=|\rho|+\min_{p^2+q^2=1}
       \Big(|qr+ph|+|qs+p\omega_3|+\|x\wedge Y\|\Big).
$$
On every compact set of the prescribed centered monic inputs,
with uniform positive constants,
$$
                       c\,\eta\ \le\ j_B\ \le\ C\,\sqrt\eta .        \tag{2}
$$
The lower bound follows from Lipschitz continuity on compact
sets, including minimization over the fixed circle, and
simultaneous centering of nearby true readouts in [PAIR-CHARTS §1](PAIR-CHARTS.md). For
outputs farther away enlarge the constant using boundedness.
For the upper bound it suffices to work at small $\eta>0$.

At a minimizing angle first correct the two scalar equations
of (1) by orthogonal projection in $(h,r),(\omega_3,s)$.
This costs $O(\eta)$. All changes are measured in the independent
coordinates of [PAIR-CHARTS §1](PAIR-CHARTS.md) inside a fixed enlarged compact region, so
$\|x\wedge Y\|\le C_0\eta$ still holds there. Write
$$
       (h,r)=\alpha(q,-p),\quad(\omega_3,s)=\beta(q,-p),
        \quad (x_3,\zeta)=(-p\alpha+q\beta,q\alpha+p\beta).
$$
This is orthogonal in the last two entries. Using $c_0,f_0$
to set $x_1,x_2$, the three entries of $x$ are therefore
freely and uniformly adjustable.

Put $R=\|x\|$. If $R\le\sqrt\eta$ set $x=0$.
For $R>\sqrt\eta$ and $|q|$ bounded below by a fixed positive
constant, project $Y$ onto the line of $x$ by changing
$N_4,N_5,N_6$. Their matrix is $-q^3 I$. This costs
$O(\eta/R)=O(\sqrt\eta)$.

It remains to handle arbitrarily small $|q|$. Near either
end, as a function of $(x,u,v)$ with the remaining coordinates
fixed,
$$
              Y=p^3(u,v,2uv)+O(|q|)
$$
uniformly including derivatives through order two.
If $\|Y\|\ge 2R$, set $\mu=x\cdot Y/\|Y\|^2$. At the current
point $\|x-\mu Y\|\le C_0\eta/\|Y\|$ and $|\mu|\le1/2$.
Solve $x=\mu Y(x)$ by contraction since its right derivative
is $O(|q|)$. The change is $O(\sqrt\eta)$.

In the remaining case put $\lambda=x\cdot Y/R^2$, so
$|\lambda|<2$ and $\|Y-\lambda x\|\le C_0\eta/R$.
One may use $Y_1,Y_2$ as local coordinates instead of $u,v$
with uniformly bounded inverse derivatives on uniform
neighborhoods. This follows by the identity linear part up to
sign at $q=0$, or by direct contraction. In these coordinates
the third component is a smooth function
$W(Y_1,Y_2,x)$ with bounded first and second derivatives,
and all first and second derivatives involving $x$ are $O(|q|)$.
It has limiting form $2Y_1Y_2/p^3$ at the two ends.

Set $a=(x_1,x_2)$, and define
$$
 B(s,t)=R\bigg(W\big((\lambda+s/R)a,\,(a,x_3+t)\big)
                 -(\lambda+s/R)(x_3+t)\bigg).
$$
Here the first input of $W$ is the pair $(Y_1,Y_2)$.
Since $\|a\|\le R$, all arguments are in uniform neighborhoods
for small enough $(s,t)$, even for small $R$.
One has
$$
 |B(0,0)|=O(\eta),\quad
 B_{ss}=O(1),\qquad B_{st}=-1+O(|q|),\qquad B_{tt}=O(|q|).
$$
Indeed differentiation in $s$ on the first input of $W$ uses
only $a/R$. There is no need to bound $\lambda+s/R$
on a fixed disk to get these second-derivative estimates.

Take a fixed small $\delta>0$ and then the fixed cutoff on
$|q|$ sufficiently small. The second derivatives along
$(\delta,1)$ and $(\delta,-1)$ are bounded strictly below
zero and strictly above zero, respectively, throughout this
disk. Choose the sign of each direction so the first derivative
at the center does not oppose the corresponding change.
Taylor's inequality and continuity give a zero with
$|s|+|t|=O(\sqrt\eta)$. These parameters set the first two
entries to $(\lambda+s/R)a$ and the third coordinate of
$x$ to $x_3+t$. The inverse change of $u,v$ and all other
costs are $O(\sqrt\eta)$. Hence the full equations (1) are
attained within this distance. This proves (2) by the closure criterion.

### Sharpness for the wedge residual

Take $L=X^4$, $H=X^8+X^3$, $D=HL$ and
$$
                G=DH+\epsilon D S+\epsilon L X.
$$
Then $h=1$, $\omega=0$, $r=s=0$, $c_0=\epsilon$, $f_0=0$,
and only $N_5=\epsilon$ is nonzero in $N$. The angle $p=0,q=1$
gives $\eta\le\epsilon^2$. But $j_B$ is bounded below by
a positive multiple of $|\epsilon|$ for all sufficiently small
nonzero $\epsilon$. Otherwise along a sequence there would be
exact closed-locus pairs within $o(|\epsilon|)$ after normalization.
The first equations force $b=o(|\epsilon|)$ since $h\to1$.
Take $q>0$. Then $x/\epsilon\to (1,0,0)$ and
$Y/\epsilon\to(0,-1,0)$ by (7) of PAIR-CHARTS, impossible in (1).
Thus the exponent $1/2$ in (2) cannot be increased for this
choice of residual, even with $h$ separated from zero.
