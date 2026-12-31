# 单连通奇维簇的完整 Abel–Jacobi 像，包含三维的纯有限群

手证。构造输入见前页。用到第 27–28 页整提升证明完整像的上界。第 4 节中的挠下界有独立证明。

**结论。** 对任意固定 $n\ge2$ 和任意有限生成阿贝尔群 $D=\mathbb Z^r\oplus G$，存在**单连通**的通常光滑复射影 $Y^{2n-1}$，使
$$
                  \operatorname{im}\mathrm{AJ}^n_Y\simeq D.
$$
这里 $\mathrm{AJ}^n_Y$ 定义在整 Betti 类为零的整 Chow 群上，目标是通常整周期的中间雅可比。像是抽象阿贝尔群。该像在 $\mathrm{CH}^n(Y)_{\rm hom}$ 与 $\operatorname{Griff}^n(Y)$ 内均有一份群截面。特别当 $n=2$ 且 $r=0$，三维目标可以给出任意纯有限群。

## 1　第一张普通截面

令 $M=2n$，取第 30 页的普通 $V^{M+1}$。在一个固定很丰沛极化的充分高幂内取很一般 $X^M\subset V$。整弱 Lefschetz 给单连通性、$H^{M-1}(X,\mathbb Z)=0$，且
$$
                H^M(V,\mathbb Z)\to H^M(X,\mathbb Z)
$$
是单射并有无挠余核。后一性质因为 $H_M(V,X;\mathbb Z)=0$，所以 $H^{M+1}(V,X;\mathbb Z)$ 无挠。这保证两者挠子群正好相同。

此处只需知道 $H^M(X)$ 中的**有理代数类**均来自 $V$。取任一循环的相对 Hilbert 标记，在很一般点可用支配完整截面空间的光滑参数层 $T$，保留原标记。对 $\mathcal X_T$ 上的循环总类应用 [Nori 连通性](https://arxiv.org/pdf/math/0403150#page=1)，因 $M+1\le 2M$，
$$
        H^M(V\times T,\mathbb Q)\ \xrightarrow{\sim}\ H^M(\mathcal X_T,\mathbb Q).
$$
单纤维限制便来自 $V$。反向第 30 页所有生成元均已是整代数。也可以对所有有理霍奇类用 [CDK 定理](https://arxiv.org/abs/alg-geom/9402009) 铺成平坦向量，再用光滑射影族的全局不变圈定理取总类，得到同一结论。后一步并非下面完整像计算的前提。

## 2　第二张普通截面的整格

在 $X$ 上取固定很丰沛极化 $A$，令 $Y\in|dA|$ 很一般且 $d$ 足够大。$Y$ 仍单连通。记 $a=c_1(A)$，$i:Y\to X$。令
$$
      K=\operatorname{im}\bigl(H^M(V,\mathbb Z)\to H^M(X,\mathbb Z)\bigr),
       \qquad P_K=\ker\{i^*:K\to H^M(Y,\mathbb Z)\}.
$$
由弱 Lefschetz 的整对偶，
$$
      i_*:H^M(Y,\mathbb Z)\xrightarrow{\sim}H^{M+2}(X,\mathbb Z).
$$
右边无挠。确实它同构于 $H_{M-2}(X,\mathbb Z)$，其挠子由 $H^{M-1}(X,\mathbb Z)=0$ 排除。因此 $P_K$ 包含全部 $G$，无须对 $d$ 加整除条件。其自由秩以乘 $a$ 在有理数上的秩计算。

取 $A$ 来自 $V$ 上的一份很丰沛线丛的限制。于是 $K_{\mathbb Q}$ 包含 $a H^{M-2}(X,\mathbb Q)$，因为 $M-2$ 次由 $V$ 限制同构。乘 $a$ 在这份子空间上已满射到 $H^{M+2}(X,\mathbb Q)$，由硬 Lefschetz 即知。故
$$
        \operatorname{rank}P_K=b_M(V)-b_{M-2}(V)=r,\qquad
                       P_K\simeq\mathbb Z^r\oplus G .
$$
此处使用了 $i_*i^*=da$ 及 $K$ 的定义。$K$ 内每一个整向量都已有整代数代表。

## 3　上下界分别在哪里用到整性

对任一整同调为零的循环 $Z$，第 27–28 页给相对整霍奇向量 $e_Z$。它的绝对分量 $\lambda_Z$ 为整且在有理上同调中代数，故由第 1 节落入 $K_{\mathbb Q}$ 的有理像。因 $K$ 饱和且含全部挠，它就在 $K$ 内，因而属于 $P_K$。用第 29 页整连接值的比较，
$$
                          \mathrm{AJ}_Y(Z)=-\nu(\lambda_Z).
$$
$H^{M-1}(X,\mathbb Z)=0$ 保证 $\nu$ 的目标就是全中间雅可比。很一般性保证 $\nu$ 在 $P_K$ 上单射。反过来 $P_K$ 的每个向量都有 $X$ 上的整代数代表，取截面即得同调为零的整循环。由此得到完整像。若只使用有理提升，这一步无法排除额外的挠点或任意增加的分母。

对自由部分选一组整基的实际循环。对每个挠坐标取第 30 页 $E_iH^{n-1}$ 的截面循环。其 $m_i$ 倍已经在 Chow 群中为零，而 Abel–Jacobi 像保证其阶不缩短且各坐标无额外关系。这给完整像的一份群截面。该像可数，所以连通曲线族中两点之差的 Abel–Jacobi 值为零，因而同一截面也给整 Griffiths 群的直和因子。

## 4　不依赖整提升定理的挠检验

此节写 $U_R=H^{M-1}(Y,R)$。第 30 页的挠类甚至可在任意上述光滑充分正的 $Y$ 上检验，毋须很一般。对 $u\in H^M(X,Y;\mathbb Z)$ 映至某一 $\lambda\in K_{\rm tors}$，$u_{\mathbb C}$ 直接落在 $U_{\mathbb C}=H^{M-1}(Y,\mathbb C)$。由于整相对群无挠，若 $\lambda\ne0$，则 $u_{\mathbb C}$ 不属于 $U_{\mathbb Z}$。其在 $U_{\mathbb C}/U_{\mathbb Z}$ 中给出的有限阶点在进一步模掉 $F^n$ 后仍保持整阶，因为 $F^n$ 与 $U_{\mathbb R}$ 零交。因而 $\nu$ 在 $K_{\rm tors}$ 上的单射只需要整弱 Lefschetz 和纯奇权，不用极高次数消失。

对指定的挠循环，$e_Z$ 直接由原簇上已给的整带支撑类限制而来，并非对未知截面循环使用第 27 页。故其实际 Abel–Jacobi 读数也有独立的同阶证明。不能由此直接断言所有特殊截面的完整像都和很一般点相同。
