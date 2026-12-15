# L08r-a：移走负槽二次预算后的全谱比中心比较

**结论。** 用 [L13k](L13k-scalar-budget.md) 和 [L08r](L08r-jacobi-remainder.md) 的记号。取实 $K\ge8$，$t=K+1,\ \theta=1/t,\ \eta=K/t$，$(a,\sigma)$ 在 $(0,1]\times(0,1)$ 的给定紧子集中，$\epsilon\ge0$ 一致充分小。设 $\beta=Z/(1+Z+\epsilon)$。则对所有 $X>0$，
$$
 \boxed{\quad\langle h,\mathcal Q(1,V_\beta)h\rangle
 \le \frac{XG_K(aX)}g-1-A+2mP-c_* X(1+X)^{K-1}\Delta^2 ,\quad
     \Delta=\frac{|1-X|}{1+X},\quad c_*>0 .\quad} \tag{1}
$$
$h,\mathcal Q,A,P,V_\beta$ 同 L08r §§1–2；此处的 $P$ 是数。常数在上述参数范围内可统一。本稿的中心是**把 $mX^K[\sigma+\eta(1-\sigma)X]$ 从第二个对角元移走且同时减小 $B$ 的中心**，不是直接重述 [L13j](L13j-moving-projection-target.md) (6)。

因此，如能证明 L08r (6) 在所需特殊向量上成立，就能推出 L13k (6)。本稿只证 (1)，不假定该切线，即不声称已经覆盖任意正斜率分布。经典证明，未 Lean，未主张首创。

## 1. 移动之后仍有正仿射余量

记 $G=G_K(a),\ b=a^K,\ g=G+\sigma b,\ m=\sigma b/g,\ E=m(1-\sigma)$，
$Z=ag,\ \zeta=a+1/g,\ C=1+R_*$，$H_0=G_t(Z/(1+Z))$，与 L13k 相同。对 $z>0$ 写
$$
 \begin{aligned}
 \widetilde Y_z&=\frac{(1+z-C-KE)X^t-t\sigma m X^K+C-E}{1+z},\\
 \widetilde H_z[\xi,\psi]
   &=(1+z-zX)|\xi|^2+
    (1+z)\big[B(\widetilde Y_z)|\xi-\psi|^2+
                     \theta(\widetilde Y_z-1)|\psi|^2\big],
 \qquad f=(1,-mX^K)^{\mathsf T}.
 \end{aligned}
$$
$B$ 是 L13j (2) 所用的标量函数。取 $v=(aX)^t,\ v_*=a^t$。在 $z=Z$ 有精确等式
$$
 \zeta^t\widetilde Y_Z-v
 =\frac{\zeta^K}{g}\left[
  C-E+\frac{H_0-C-KE}{ab}v-\frac{t\sigma^2}g v^\eta\right].
 \tag{2}
$$
只须代入 $H_0=1+Z-Z^t/(1+Z)^K$，并用 $\zeta^t/(1+Z)=\zeta^K/g$。现用 $v^\eta\le\theta+\eta v$；方括号下界的常数项和一次系数分别为
$$
 C-E-\frac{\sigma^2}g>0,\qquad
 \frac{H_0-C-KE-Ka\sigma m}{ab}>0 .
$$
前者因 $E+\sigma^2/g\le\sigma/g<1\le C$，后者因 $E+a\sigma m\le m$ 及 L13k (2) 的第一条 $H_0>C+Km$。因此
$$
                   \zeta^t\widetilde Y_Z-v\gtrsim 1+v. \tag{3}
$$
这里和下文的隐常数均可只取决于固定紧参数与 $K$。

## 2. 从严格 Schur 差得到标量严格缺口

记 $D=G_K(aX)/g,\ \mathcal A[\xi,\psi]=(1+X)|\xi-\psi|^2+(1+X^t)\Delta^2|\psi|^2$。先证明
$$
             \widetilde H_Z-D^{-1}ff^{\mathsf T}\succeq c_1\mathcal A .
 \tag{4}
$$
这正是 L13j §2 的二阶阵差 $H_*-\mathcal M$，**只把** $B(Y_*)$ 换成 $B(\widetilde Y_Z)$。确实 (L13k (4))
$$
       (1+Z)\theta(Y_*-\widetilde Y_Z)
            =mX^K[\sigma+\eta(1-\sigma)X],
$$
正好是 L13j (5) 的第二份对角预算。于是按 $(\xi-\psi,\psi)$ 顺序，原 L13j (8) 的交叉系数和末对角系数原封不动。为明确归一化，直接将 (4) 左边除以 $g$；得到系数
$$
 \begin{aligned}
 L&=\zeta(1+B(\widetilde Y_Z))-R(v),\\
 M&=\lambda_*[R(v_*)-R(v)],\\
 N&=\lambda_*^2[R(v_*)+R'(v_*)(v-v_*)-R(v)],\\
 R(s)&=\frac{1-s}{1-s^\eta},\qquad \lambda_*=1-\sigma/g>0 .
 \end{aligned}
$$
例如首项用 $R(v)=aX+1/G_K(aX)$，另两项见 L13j (7)–(8)；两次归一的总因子为 $(ZX)/(aX)=g$。

对于严格凹函数记 $\mathcal T_F(y;s)=F(y)+(F(y)-F(s))^2/[F'(s)(y-s)-F(y)+F(s)]$，在同点按二阶延拓。令 $F(y)=y^\theta$。于是
$$
 L-M^2/N
   =\mathcal T_F(\zeta^t\widetilde Y_Z;\zeta^t)
                      -\mathcal T_R(v;v_*).
 \tag{5}
$$
因为 $v_*\le1,\ \zeta\ge a+1/G_t(a)=(1-v_*^{1+\theta})/(1-v_*)$，用 [L13e](L13e-stieltjes-transfer.md) (4)、其 §3 的严格单调性和 (3)，(5) 在 $0\le v<\infty$ 处严格正；$v=v_*$ 用连续延拓。$v\to\infty$ 时，$\mathcal T_R(v;v_*)/v^\theta\to1$，第一项除以 $v^\theta$ 的极限由 (3) 一致严格大于 $1$。这是因为两项中的分数余项均为 $O(v^{2\theta-1})$。因此
$$
 L-M^2/N\gtrsim 1+X,\qquad
 N\asymp(1+X^t)\Delta^2,\qquad |M|\lesssim(1+X)\Delta .
$$
末两式由严格凹性、$R''<0$ 及端点极限，和 L13j §2 一样。由此 $M^2/N\lesssim 1+X$，将 $N$ 减去足够小的固定比例后 Schur 差仍控制 $1+X$，证得 (4)，同时包含 $X=1$ 的退化点。

## 3. 谐预算扰动

把 $Z$ 换为 $z=Z/(1+\epsilon)$，其余 $m,C,E$ 和向量 $f$ **保持不动**。由 (3) 以及 $\partial_z\widetilde Y_z=O(1+X^t)$，在所需短区间有 $\widetilde Y_z\asymp1+X^t$。由于 $B$ 是正的递增凹函数，$sB'(s)\le B(s)\lesssim 1+s^\theta$，故
$$
             \partial_z[(1+z)B(\widetilde Y_z)]=O(1+X).
$$
在坐标 $(\xi-\psi,\psi)$ 中，首项 $1+z-zX$ 的微分为 $1-X$，交叉系数亦然；末项的总微分则为 $1-X+\theta(X^t-1)$，即 $O((1+X^t)\Delta^2)$。交叉项用 $|1-X|=(1+X)\Delta$ 和 $1+X\lesssim 1+X^t$ 配方。因此
$$
       |(\widetilde H_z-\widetilde H_Z)[\xi,\psi]|
                            \lesssim\epsilon\mathcal A[\xi,\psi].
$$
故 (4) 可小减常数后改用 $\widetilde H_z$。而
$\widetilde H_z[\xi,\psi]\lesssim(1+X)|\xi-\psi|^2+(1+X^t)|\psi|^2$，所以
$$
      \widetilde H_z-D^{-1}ff^{\mathsf T}\succeq c_2\Delta^2\widetilde H_z .
$$
在 $X=1$ 亦有 $\widetilde H_z\succ0$，由 (4) 的扰动版和 $f^{\mathsf T}(1,1)=1-m>0$ 可知。代入 $\widetilde H_z^{-1}f$，得到
$$
 f^{\mathsf T}\widetilde H_z^{-1} f\le D(1-c_2\Delta^2).
$$
注意 $D\asymp (1+X)^{K-1}$。此时用 L08r (3) 的单列情形：$\lambda=\beta$，$H=G_t(\beta)$，$b_j=1$，且 $A,h$ 不因 $H$ 改动。即得 (1)，证毕。
