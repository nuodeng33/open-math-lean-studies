# 一般光滑截面使相对虚类只剩下最高的几层

沿用[第 1 份](./01-finite.zh.md)的 $X,n=2p,L,d,B,T=mB$。选择可数子域 $k_0\subset\mathbb C$，使 $X,L$ 有定义。设 $W\subset H^0(X,L^d)$ 在 $k_0$ 上有定义，$B$ 的方程 $f$ 在 $\mathbb P(W)$ 的坐标对 $k_0$ 代数独立，指某个仿射图内的各坐标。要求
$$
 W\otimes H^0(B,K_B((p-1)B))
 \longrightarrow H^0(B,K_B(pB))
 \tag{1}
$$
以及将 $p$ 替换成 $p+1,\ldots,m(p-1)$ 的各映射满射。若 $W$ 是完整线性系，充分大 $d$ 时成立。确切地，固定 $k\ge p$，在 $X^2$ 上用对角理想和丰沛的 $L\boxtimes L^k$ 大幂，得到
$$
 H^0(X,L^d)\otimes H^0(X,K_X(kB))\twoheadrightarrow
 H^0(X,K_X((k+1)B)).
$$
限制到 $B$，用伴随公式及 $H^1(X,K_X(kB))=0$ 即得。后文给出统一全部 $k$ 并限制参数数目的办法。

## 1　精确计算

在第 1 份式 (4) 的零次坐标中，有
$$
 \boxed{\ H^n(F^p D_\mathbb Q(T,B))
   = H^{n-1}(X,I^{m(p-1)+1}/I^{mp}).\ }
 \tag{2}
$$
两侧都通过自然包含读取于 $H^{n-1}(X,I^p/I^{mp})$。右侧中的元素绝对微分后已经被第 1 份 $C^1$ 的分母截去，故确实在左侧。

反向设 $\eta$ 在左侧，已知它来自第 $k$ 层 $H^{n-1}(I^k/I^{mp})$，其中 $p\le k\le m(p-1)$。从 $k=p$ 开始。各个向上包含在此次数上单射，因为商在 $n-2$ 次上同调消失。记其首项为 $\bar\eta_k\in H^{n-1}(B,\mathcal O_B(-kB))$。

对任意 $\mathbb C/k_0$ 的域导子 $D$，利用固定的 $X$ 的 $k_0$ 模型使它作用在 $X$ 的函数层上。将绝对微分与此导子收缩。所得从 $I^k/I^{mp}$ 出发的加性层映射落在 $I^{k-1}/I^{m(p-1)}$，后者在 $H^{n-1}$ 上单射到 $I^{p-1}/I^{m(p-1)}$ 的同次群。故该收缩在 $\eta$ 上为零。再取首项，局部恒等式
$$
 D(f^k g)=k f^{k-1}D(f)g+f^kD(g)
$$
给出
$$
 k\,(Df)|_B\cdot\bar\eta_k=0
 \quad\text{于 }H^{n-1}(B,\mathcal O_B(-(k-1)B)).
$$
取 $k_0$ 定义的局部平凡化即可，改变方程尺度也只改变参数方向模 $f$。由坐标独立，坐标导子可延拓到 $\mathbb C$，所有 $(Df)|_B$ 张成 $W|_B$。由 Serre 对偶以及 (1) 的第 $k$ 个版本，$\bar\eta_k=0$。故它来自第 $k+1$ 层，归纳完成。推导没有假定 $\eta$ 本身的系数与 $f$ 独立。

## 2　相对代数类不可能给出非零的中间霍奇方向

设 $\alpha\in F^p H^n_{\mathrm{dR}}(X)$，且 $\alpha|_T$ 是某个 $z\in K_0(T)_\mathbb Q$ 的 $\operatorname{ch}^-_{p,\mathbb C}$，其中 $z|_B=0$。则
$$
 \boxed{\alpha\in F^{m(p-1)+1}P.} \tag{3}
$$
确实由[第 2 份](./02-relative.zh.md)的纤维图，有 $\gamma\in F^pH$ 送到 $\alpha$，且 $\rho_p\gamma$ 由绝对零次坐标 $\eta$ 给出。经
$$
 H^{n-1}(I^p/I^{mp})\xrightarrow{\partial}H^n(I^{mp})
 \longrightarrow H^n(I^{m(p-1)+1})
$$
该元素为零，因 (2) 和连接的自然性。另一方面这复合正是 $\gamma$ 在最后一个群的零次读数，至多差总符号。按第 2 份式 (1)，$\gamma\in F^{m(p-1)+1}H$，推出 (3)。

反向若 $\alpha\in F^{m(p-1)+1}P$，可取 $\gamma$ 在紧支撑的同一滤过层。算术联络降低滤过至多一次，第 2 份式 (5) 给相对虚类。因此 (3) 实为充要条件。特别是 $m=2$ 时，右侧是 $F^{2p-1}P$，与 $(p,p)$ 的交为零。对所有 $p\ge2$ 均排除非零的 $(p,p)$ 类。这个排除对 $B$ 取一般性时不用把 $\alpha$ 加到 $k_0$。

## 3　确实存在的反例

取 $X=\mathbb P^p\times\mathbb P^p$，$L=\mathcal O(1,1)$，以 $u,v$ 表示两个超平面类。取
$$
 \alpha=\sum_{i=0}^p(-1)^i u^i v^{p-i}.
$$
它非零，乘 $u+v$ 为零，且在 $\mathbb Q$ 上已有代数代表。尤其 $\nabla_X\alpha=0$，并有绝对负循环提升。对上面的一般 $B$，却不存在约化到 $B$ 后在 $K_0(B)_\mathbb Q$ 为零而在 $T$ 上给出 $\alpha|_T$ 的虚类。对同一 $X,\alpha$ 取代数数域上的光滑 $B$ 时，第 2 份第 4 节恰好给出这种虚类。

因此在一般 $B$ 上仅凭 $\nabla_X\alpha=0$ 或绝对滤过提升，不能把 $\alpha$ 在 $B$ 上复系数同调为零直接换成绝对相对提升。另一方面 $\alpha$ 的代数代表在 $X$ 上的 $K_0$ 类当然可以限制到 $T$，此时其限制到 $B$ 的虚类必须非零。
