# 完全交的指定方向可在一张固定光滑截面的所有厚度上同时读出

**几何手证。** 设 $i:X\hookrightarrow Y$ 为光滑很丰沛截面，$\dim X=n=2p\ge4$，$Y$ 光滑连通射影，$X=(F=0)$，$F\in H^0(Y,L^d)$，其中 $L$ 很丰沛且 $d\ge2$。设
$$
                e\in H^p(X,\Omega_X^p),\qquad i_*e=0.
$$
若 $Y$ 是光滑射影完全交，$L$ 来自通常超平面，则此核恰为 $X$ 的中次本原部分。下文在任意 $Y$ 上作构造，在完全交情形给代数性的双向判断。

对 $e$ 先要求存在 $y\in F^pH^n_{\rm dR}(X/\mathbb C)$，满足
$$
              \mathrm{gr}_F^p y=e,\qquad \nabla_{\mathbb C/\mathbb Q}y=0.
                                                                    \tag{1}
$$
此条件适用于代数数模型上所有分次坐标为代数数的方向，也适用于已有绝对提升的方向。它没有将任意贝蒂有理类自动看成算术水平。以下实际构造不必在参数空间按厚度重选成员。

## 一　两枚有显式逆的对应

在以线为点的 $\mathbb P_Y(\mathcal O\oplus L\oplus L)$ 上，记齐次坐标为 $(w,u,v)$。取
$$
       W=(u^d+v^d=F w^d),\qquad
       D=(u=v)\subset W,\qquad q:W\longrightarrow Y .
$$
$u,v$ 的丛是 $\mathcal O(1)\otimes q^*L$，$w$ 的丛是 $\mathcal O(1)$。$W$ 光滑，在 $w\ne0$ 只需检查 $u=v=0$，此时由 $X$ 光滑；在 $w=0$ 两枚末坐标都非零。$D$ 光滑，同样可用 $2u^d=F$ 的仿射表达。交换 $u,v$ 的对合记作 $\sigma$，它逐点固定 $D$。

对 $\lambda^d=-1$，令 $P_\lambda$ 为 $F=0,\ u=\lambda v$，则 $P_\lambda=\mathbb P_X(\mathcal O\oplus L)$。写 $j_\lambda:P_\lambda\to W$，$r_\lambda:P_\lambda\to X$。置
$$
               C_\lambda=j_{\lambda*}r_\lambda^*,\qquad
               C_\lambda^t=r_{\lambda*}j_\lambda^* .
$$
对 $\lambda\ne\mu$，两除子沿 $X$ 横截，故 $C_\lambda^t C_\mu=1$。因为 $\sum_\mu P_\mu=q^*X$ 在任一 $r_\lambda$ 纤维次数为零，$N_{P_\lambda/W}$ 在该纤维次数为 $1-d$，自交给 $C_\lambda^t C_\lambda=1-d$。选一枚 $\lambda\ne\lambda^{-1}$，得到
$$
       C=C_\lambda-C_{\lambda^{-1}},\qquad
             \sigma^*C=-C,\qquad C^t C=-2d\,1 .                        \tag{2}
$$
这里至少有两枚这样的不同根，因为 $d\ge2$。等式可直接用于 Chow 群及其循环类。传入时次数升二且型别升 $(1,1)$，返回时相反。

若 $Y=\mathbb P^{n+1}$、$L=\mathcal O(1)$，这就是把二元费马式接到已给超曲面的锥线对应。可对照 [Shioda–Katsura 的费马簇构造](https://projecteuclid.org/journals/tohoku-mathematical-journal/volume-31/issue-1/On-Fermat-varieties/10.2748/tmj/1178229881)及 [Duque Franco、Villaflor Loyola 的连接循环周期](https://arxiv.org/abs/2312.17222)。本页用的是一般 $Y$ 上实际的两个射影直线丛及下一节对有限边界的消去。

## 二　一个固定的有限次读数已能取回整个本原方向

$D$ 在 $W$ 上不丰沛。$w=0$ 给 $d$ 份互不相交的截面 $E_\mu\simeq Y$，实为 $u/v=\mu$ 的位置，与 $D$ 均不交。用 $u,v$ 及 $w$ 乘 $H^0(Y,L)$ 的基作映射
$$
                 \pi: W\longrightarrow \bar W\subset\mathbb P^{M+2},
               \qquad M+1=h^0(Y,L) .
$$
取概形像。在 $w\ne0$ 处，由 $L$ 的闭嵌入和局部平凡化立即恢复全部坐标。每个 $E_\mu$ 被压到一个不同点。$\pi$ 在 $D$ 的开邻域同构，$D$ 正是 $\bar W$ 上的丰沛超平面 Cartier 除子，且 $\mathcal O_W(D)=\pi^*\mathcal O_{\bar W}(1)$。以下把 $D$ 及其任何加厚视作两边共同的概形。

写 $r=p+1$。任给 $b\in\ker[i_*:H^p(X,\Omega_X^p)\to H^{p+1}(Y,\Omega_Y^{p+1})]$。在 $E_\mu$ 附近，$C_\lambda(b)$ 若 $\lambda\ne\mu$ 则限制为零，若 $\lambda=\mu$ 也限制为零。后者因为在此开部 $q$ 光滑，且删掉其它 $P_\nu$ 后，$P_\mu$ 就是 $X$ 的光滑换底。故限制等于 $q^* i_* b=0$。由 $\pi$ 适当，可将各个开邻域缩成各对应点某开邻域的整个逆像。

令 $s_D$ 为截面。存在只依赖这份几何的 $a_0$，使
$$
      s_D^a C(b)=0\quad\text{在 }H^r(W,\Omega_W^r(aD))
                                   \quad(a\ge a_0).                  \tag{3}
$$
确实，由 Leray、投影公式及 $\bar W$ 上 Serre 消失，右端群对充分大 $a$ 自然等于
$$
        H^0(\bar W,(R^r\pi_*\Omega_W^r)(a)).
$$
该层只支撑在收缩的有限点，前段实际开邻域上的消失便足够。此处不对 $W$ 上的 $D$ 套用丰沛消失。

若 $\gamma\in H^r(W,\Omega_W^r)$ 在 $H^r(aD,\Omega_W^r|_{aD})$ 中为零，可从负扭群提升它。由 (3) 配对得到
$$
                      \langle C^t\gamma,b\rangle=0
                       \quad\text{对上述全部 }b .                     \tag{4}
$$
因此对一切 $a\ge a_0$，把普通丛读数限系数到 $aD$，再取环境上任一原像时，$C^t$ 后的本原投影不受选择影响。这里及下文对完全交 $Y$ 用 $H^n(X)=\mathbb Q h^p\oplus H^n(X)_{\rm prim}$，$h=c_1(L|_X)$。一般 $Y$ 上的 (4) 只按所示核上的配对理解。

## 三　相容整类与有限厚度内的代数实现

假定 (1)。$C(y)$ 是水平的 $F^{p+1}$ 类。可在共同定义域上将 $X,Y,L,F$ 及两份对应一起铺开，代数对应的拉回和 Gysin 都与 Gauss–Manin 联络相容。由主册 JetCriteria 第 9 份取绝对负循环的第 $r$ 片，再施 $(1-\sigma^*)/2$ 使其反号。这一投影先在有理负循环同调内进行。按主册 1246 的单反射截面，在所有 $m\ge1$ 同时得到
$$
           z_m\in K_0(mD),\quad z_{m+1}|_{mD}=z_m,\quad z_1=0 .
$$
其普通第 $r$ 项的系数限制到 $(m-1)D$ 恰为 $C(e)$ 的限制。依据是 $\Omega^r_{mD}|_{(m-1)D}=\Omega_W^r|_{(m-1)D}$ 以及绝对陈特征的自然性。因此当 $Y$ 为完全交时，由 (2)–(4)，每个 $m\ge a_0+1$ 都能从这套读数恢复原 $e$。

对这样的 $m$，有**逐方向的等价**：
$$
 \begin{split}
 e\text{ 是有理代数类}\quad\Longleftrightarrow\quad&
 \exists v\in K_0(W)_\mathbb Q,\quad
 \mathrm{ch}_r(v)|_{(m-1)D}=C(e)|_{(m-1)D}\\
 &\hspace{16mm}\text{在 }H^r((m-1)D,\Omega_W^r|_{(m-1)D})\text{ 中}.
 \end{split}                                                        \tag{5}
$$
正向对 $C(e)$ 所对应的循环取结构层及消解。反向用 (4)，取
$-(2d)^{-1} C^t\mathrm{ch}_r(v)$，其本原投影正是 $e$。在完全交上，这一步只须减去 $h^p$ 的有理倍，故已给出环境有理代数循环。没有要求 $v$ 在整群中恰好限制成预制的 $z_m$。

更具体地，对每个 $m\ge a_0+1$，在下列条件内计费。取 $mD$ 上的实际丛 $F_m$，要求秩 $2(n+1)$，$D$ 上总 Betti 陈特征仅含秩，并且第 $r$ 项普通读数限系数到 $(m-1)D$ 等于 $C(e)$ 的某个非零有理倍。这样的丛一定存在。由 $z_m$ 的有限丛差，按[固定曲线第二节](./fixed-curve.md)取高扭降秩，利用 $z_1=0$ 及所有低于 $r$ 的普通分次为零即可。选一条由 $D$ 上很丰沛极化 $\mathcal O_D(D)$ 切出的固定光滑完整交曲线 $C_0$，令
$$
                         u_m(e)=\min_{F_m} h^0(C_0,F_m|_{C_0}).
$$
若 $e$ 是有理代数类，则可以取环境纯第 $r$ 项虚类并清分母，再在 $\bar W$ 的 $D$ 邻域按相同步骤固定两次降秩。使用的环境丛先在光滑 $W$ 上取，选共同的正扭时可以在 $W$ 上使用任一很丰沛线丛。因 $C(e)|_D=0$，这给一致有界的 $u_m(e)$。

反向，[三维旗](./fixed-threefold.md)至[一条曲线](./fixed-curve.md)的消失只用 $D$ 内部及其法丛。超过阈值后取得形式丛。此时对 $\bar W$ 上的丰沛 Cartier 除子 $D$ 应用 [SGA 2 XII 定理 3.1](https://grothendiecksga.com/read/sga2/en/XII-3.html)。形式丛在 $D$ 邻域取得实际代数化，因而也在 $W$ 的同一开邻域给出丛。延成相干层并在光滑 $W$ 上消解，用 (5) 即可。故
$$
 e\text{ 不是有理代数类}
              \quad\Longrightarrow\quad
                     1+u_m(e)\ge c\,m^{1/4}
$$
对某个固定正常数成立。这里没有对 $\bar W$ 的奇点假设整齐的全局消解，也没有将 $D$ 在 $W$ 上误当成丰沛。

## 四　覆盖范围

若 $X$ 是一般意义的光滑射影完全交，为保证上文 $Y$ 光滑，可将次数最小的一条非线性方程留在最后。先去掉线性方程缩小射影空间。按次数从大到小选取 $c-1$ 条一般组合，保留的各方程在 $X$ 上法向独立。第 $i$ 步的原剩余生成元中，待选的是次数最大的一条，故其可变系统在上一光滑交上除 $X$ 外无基点。沿 $X$ 保持独立性，远离 $X$ 由 Bertini 取光滑成员。三角换基使最后保留的方程切出原 $X$。因此本页包括全部非线性的光滑射影完全交。线性情形无本原目标。

更一般地，若 $X$ 只是某光滑射影 $Y$ 的很丰沛除子，可先在 $Y$ 上用该除子的完整线性系作嵌入，沿普通射影空间的一般坐标平方映射作有限平坦换底。一般坐标使 $Y,X$ 都与所有坐标分层横截，故换底所得 $Y',X'$ 都光滑，必要时按 $Y'$ 的连通分量处理。每个分量上的丰沛除子连通。新除子线丛是新很丰沛线丛的二次幂。对满足 $i_*e=0$ 的类，换底后仍满足相同的核条件。若原 $Y$ 不再是完全交，这里不附加 (5) 的反向代数性，仅得到 (4) 意义下的核上配对及对应的实际整系统。若能在 $Y$ 上以代数对应实现相关逆 Lefschetz，核上的正交投影也可用代数对应取得，进而可取完全交版本的反向推断。

这页给出了跨到另一张固定光滑截面的正面构造。没有对任意复输入证明 (1)，没有给出一般完全交的有界 $u_m$，也没有把有限层实现当成原类的代数性。
