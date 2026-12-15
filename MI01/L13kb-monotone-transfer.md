# L13k-b：从纯锚点转移到实际双极点，及显式低谱比阈值

**位置。** 用 [L13k](L13k-scalar-budget.md) 的**同一组**实列权和 [L08r](L08r-jacobi-remainder.md) 的 Jacobi 表示。给出实际特殊向量满足 L08r (6) 的一个单调性充分条件，以及不含列分布的可验收范围。对实 $K\ge8,\ t=K+1$，在余支 $1/K\le a\le1$，该条件至少覆盖
$$
               0<X\le(1+10 Kt^2)^{-1/K}. \tag{1}
$$
因 [L08ra](L08ra-shifted-center.md) 的严格中心比较，L13k (6) 在此范围成立，保留其全部一致余量。这个显式阈值随 $K\to\infty$ 趋于 $1$；它**不是**已对一个固定 $K$ 接通至谱比 $1$ 的声明。$a\le1/K$ 时 $Z=ag\le a/(1-a)\le1/(K-1)$ 已有 [L13g](L13g-transposed-saddle-harmonic.md) 的原问题分支，不要求这组加强切线。谱比 $X$ 不指压缩表行长比或夹角。经典推导，未 Lean；不宣称已解决全部近正交下界或原题。

## 1. 对任意单调形变的锚点转移

取实 $t>1$，$K=t-1$。沿用 L08r 的概率测度 $\nu$、$0<s<t$、$f_v(s)=(1+(v^t-1)s/t)^{-1}$，本节以 $\mathbb E$ 表示按 $\nu$ 取均值。设
$$
 0<\lambda<1,\qquad v\ge1,\qquad
 r^t\ge\lambda^t+(1-\lambda^t)v^t,\qquad
 \lambda^K\le\varphi\le1 .
$$
若非零实有界函数 $x$ 在乘以一个固定符号后非负，且 $x/f_v$ 在同一符号下不减（均按几乎处处代表），则
$$
 \lambda|\mathbb E(1-\varphi f_r)x|^2
        <(r-\lambda)\mathbb E\,s(1-\lambda\varphi^2f_r)x^2. \tag{2}
$$
这是从 [L08rb](L08rb-jacobi-pure-anchor.md) (1) 的单一纯向量到一整个单调锥的转移，不是一个全算子序。

**第一步，降低 $r$。** 改符号使 $x\ge0$。对一切实 $k$ 考虑
$$
 \mathcal F=(r/\lambda-1)k^2+
     \mathbb E\left[s(1-\lambda\varphi^2 f_r)x^2
                          -2k(1-\varphi f_r)x\right].
$$
(2) 等价于 $\inf_k\mathcal F>0$。固定 $x$，有
$$
 \partial_r\mathcal F=(r^K/\lambda)\mathbb E f_r^2(k-\lambda\varphi s x)^2
               \ge0 ,
$$
用了 $\mathbb E f_r^2=r^{-K}$，与 L08rb §2 相同。故只须取最小 $r$。

**第二步，降低 $\varphi$。** 此时 $r\ge1$，故 $f_r$ 不增，而 $s x$ 不减，后者由 $s f_v$ 不减得出。在概率 $x\,d\nu/\mathbb E x$ 中用反向 Chebyshev 得
$$
       \frac{\mathbb E s f_r x^2}{\mathbb E s x^2}
            \le\frac{\mathbb E f_r x}{\mathbb E x}.
$$
所以 $(\mathbb E x-\varphi\mathbb E f_r x)^2/
(\mathbb E s x^2-\lambda\varphi^2\mathbb E s f_r x^2)$ 随 $\varphi$ 不增：
分母严格正，导数符号由
$\lambda\varphi\mathbb E x\,\mathbb E s f_r x^2
          -\mathbb E f_r x\,\mathbb E s x^2\le0$
和非负因子决定。只验 $\varphi=\lambda^K$ 即可。

**第三步，恢复纯锚点。** 写 $B=1-\varphi f_r,\ W=s(1-\lambda\varphi^2 f_r)$，
$\delta=(v^t-1)/t,\ \gamma=(1-\lambda^t)\delta$。则
$$
 \frac{W f_v}{B}
       =\frac{s}{1+\delta s}
              \left[1+\frac{\varphi(1-\lambda\varphi)}{1-\varphi+\gamma s}\right]
$$
严格递增。实际导数乘 $(1+\delta s)^2$ 为
$$
 1+\frac{\varphi(1-\lambda\varphi)(1-\varphi-\delta\gamma s^2)}
                    {(1-\varphi+\gamma s)^2}\ge1-\varphi>0,
$$
因为 $(1-\lambda\varphi)\delta=\gamma$。在概率 $Bf_v\,d\nu/\mathbb E(Bf_v)$ 下对 $W f_v/B$ 与 $(x/f_v)^2$ 用 Chebyshev，再对 $x/f_v$ 用 Jensen：
$$
       \frac{\mathbb E W x^2}{\mathbb E W f_v^2}
              \ge\left(\frac{\mathbb E B x}{\mathbb E B f_v}\right)^2 .
$$
故 L08rb (1) 推出 (2)。以上只用了正测度，并未将任意谱函数当作单调函数。

## 2. 实际向量的一个代数入口

以下取 L13k 的参数范围（含固定紧界），并用 L08r 的
$$
 \beta=\frac Z{1+Z+\epsilon},\quad H_\beta=G_t(\beta)\le H,\quad u=1/X,\qquad
 A=\frac{C+KE+t\sigma m u-(C-E)u^t}{t}.
$$
设 $u>1,\ A<0$。写
$$
 U=\frac{u^t-1}{t},\quad
 \delta=-A/H,\quad v^t=1+t\delta,\quad p_*^t=1+t\delta(1-\beta^t),
 \quad \chi=\frac{1-\beta}{p_*-\beta}
     \left(1-\frac{tm H_\beta}{H[p_*,u]y^t}\right),\quad
 q_0=\frac{m U}{m-A\chi}.
$$
此处 $q_0$ 不是 Schatten 指数；$[p_*,u]y^t$ 为函数 $y^t$ 的一次差商。
有 $0<\delta<U$：由
$$
      -A=(C-E)U-m[1+\sigma(u-1)] \tag{3}
$$
及 $H>C$。又 $1<p_*<v<u$，差商至少为 $t$，故 $\chi>0$。
L08r (7) 经**固定符号和固定因子**归一化即
$$
 x_0(s)=f_{p_*}(s)(1-q_0s f_u(s)),\qquad
 \frac{x_0(s)}{f_v(s)}
 =\frac{1+\delta s}{1+\delta(1-\beta^t)s}\,
       \frac{1+(U-q_0)s}{1+U s}.
$$
若
$$
                            q_0\le\delta\beta^t, \tag{4}
$$
则 $U-q_0\ge\delta(1-\beta^t)$，从而 $x_0>0$ 且比值的对数导数
$$
 \frac{\delta\beta^t}{(1+\delta s)(1+\delta(1-\beta^t)s)}
                 -\frac{q_0}{(1+Us)(1+(U-q_0)s)}
$$
处处非负。对每一个列角 $\lambda=\lambda_j$ 都有
$r^t=1+t\delta(1-\lambda^t)$ 且
$\varphi=[\lambda,\beta]y^t/G_t(\beta)\in[\lambda^K,1]$（见 L08rb §2）。
故 §1 给出实际的 L08r (6)。列权未按 $X$ 重新分配。

## 3. 一致的显式阈值

在 (1) 下 $U\ge10 K t u$。由 $G_K(a)\ge K a^K$、
$Z/(1+Z)\ge a K/t$（见 L13ka §2），一致充分小的 $\epsilon$ 给
$$
 m\le1/t,\qquad
 \beta^t\ge a^t/4=ab/4,\qquad
 a+1/g\le a+1/G_K(a)=1+b/G_K(a)\le1+1/K .
$$
第二条用 $(K/(K+1))^{K+1}\ge(8/9)^9>1/4$；相应左式随 $K$ 递增。
因 $C\ge1,\ E\le m,\ U\ge u$，(3) 给 $-A\ge(1-2/t)U\ge7U/9$。又 $p_*\le u$、$1/(1-\beta)\le1+Z$，故
$$
 \chi\ge\frac{8(1-\beta)}{9u},\qquad
 q_0\le\frac{81}{56}m(1+Z)u
       \le\frac{729}{448}b u,\qquad
 \delta\beta^t
       \ge\frac{7Uab}{36t}\ge\frac{70}{36}b u .
$$
末项用了 $H\le t$ 与 $Ka\ge1$。这严格给 (4)，证得 (1) 的全部入口条件。继以 L08r §3 和 L08ra 的中心式即得 L13k (6) 及其严格余量。本稿在实参数上直接证明，不依赖离散采样。
