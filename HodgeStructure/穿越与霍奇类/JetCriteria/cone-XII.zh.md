# 锥面取值十二　把任一张簇的整套 Lefschetz 标准猜想放到单张二次方程的唯一消失霍奇线

给任意光滑连通复射影簇 $Z$，$m=\dim Z\ge1$，固定很丰沛极化 $h$。记 $B(Z,h)$ 为对每个 $0\le i<m$，
$$
           h^{m-i}:H^i(Z,\mathbb Q)\longrightarrow H^{2m-i}(Z,\mathbb Q)
$$
的逆由实际有理代数对应实现。

**工作手证。** 可以先不作任何未知投影，构造[第十一份](./cone-XI.zh.md)中一张环境 $Y$、一个丛 $U$，再取一次充分大 $d$ 和很一般 $(a,b)$。写 $X=(b(a)=0)$，$\dim X=2p$。则
$$
 \boxed{\quad B(Z,h)\ \Longleftrightarrow\
           \exists\,x\in \mathrm{CH}^p(X)_{\mathbb Q},\quad
            \mathrm{cl}(x)\ne0,\qquad j_*\mathrm{cl}(x)=0 .\quad}        \tag{1}
$$
这里 $j:X\to Y$ 是光滑丰沛截面。满足同样条件的有理霍奇方向总是恰好一维，已知的一份实际光滑 $p$ 维子簇在该线上的正交投影非零。证明将**所有次数**装入同一张连通光滑簇和同一份实际向量丛，不要求多个分量逐个检验。

这仍是标准猜想的一份等价几何检验，未证明 (1) 右边无条件成立，更没有把这一标准猜想当成通常有理霍奇猜想。

## 一　先在平方上认出全部逆

令 $M=Z^2$，$L=h_1+h_2$，$\Delta$ 为对角类。定义
$$
       \gamma_r=(L^{2r})^{-1}(h_1^r\Delta)\in H^{2m-2r}(M),
                                  \qquad 1\le r\le m .                \tag{2}
$$
则 $B(Z,h)$ 等价于全部 $\gamma_r$ 都代数。

细节如下。对 $0\le a\le m$ 记 $P^a$ 为 $Z$ 的本原 $a$ 次，$l=m-a$。取一组基 $v_j$ 及 $P^a$ 内的对偶基 $u_j$，约定 $\int_Z v_k u_j h^l=\delta_{kj}$。写 $\psi_a=\sum_j u_j\boxtimes v_j$。由 Lefschetz 分解的正交性，按对应先乘源类再乘核的约定，
$$
        \Delta=\sum_{a=0}^m \psi_a
                   \sum_{k=0}^{m-a}h_1^k h_2^{m-a-k}.                \tag{3}
$$
每个内项都对 $h^{l-k}P^a$ 取恒等、对其他串取零，故奇次的极化号已含在 $u_j$ 的约定中。次数 $i<m$ 的 Lefschetz 逆在双次 $(i,i)$ 的核恰是
$$
                    \sum_{a+2k=i}h_1^k h_2^k\psi_a .
$$
故有 $\psi_a$ 的代数性即得 $B$。反向也成立。按 $i$ 递增，由此前各 $\psi_a$ 和 (3) 已能作出所有次数小于 $i$ 的纯次数投影。对给定的余维 $i$ 逆对应，先在 $Z^2$ 上两端分别作用恒等减去这些投影。由于总次 $2i$，只余 $(i,i)$，扣掉已知项便得 $\psi_i$。末项 $\psi_m$ 再用 (3) 取得。

在每一枚 $\psi_a$ 上，$h_1,h_2$ 所张成的非零串等于
$\mathbb Q[x,y]/(x^{l+1},y^{l+1})$ 的相应单项式表。乘 $(x+y)^{2r}$ 使总指数 $l-r$ 到 $l+r$ 同构，例如在 $\mathbf P^l\times\mathbf P^l$ 上用硬 Lefschetz。因此 (2) 是各 $\psi_a$ 乘有理多项式的和，$a>m-r$ 的项全被 $h_1^r$ 消掉。在 $a=m-r$ 处恰为
$$
                       \binom{2r}{r}^{-1}\psi_{m-r},
$$
因 (3) 乘 $h_1^r$ 只留该串顶端 $h_1^r h_2^r$。若 $P^a=0$ 此项直接略去。按 $r=m,m-1,\ldots,1$ 的顺序，以低次 $\psi_a$ 逐步扣除就得到全部 $\psi_i$ 的代数性，证毕。

## 二　一次乘极化就同时容纳全部 (2)

设 $T=(\mathbf P^1)^{2m-1}$，$\eta_i$ 为各位置的超平面类，$\eta$ 为它们的和。令
$$
 \theta_i=\prod_{k=1}^i(\eta_{2k-1}-\eta_{2k}),\qquad 0\le i<m.
$$
$\eta^{2m-2i}\theta_i=0$，因为每个用过的坐标对的和消去其差。设
$$
    Y_0=M\times T,\quad H_0=L+\eta,\quad k=2m,\quad
    z=\sum_{r=1}^m h_1^r\Delta\ \boxtimes\theta_{m-r}\in\mathcal A^k(Y_0).
$$
$Y_0$ 维数 $2k-1$。乘 $H_0$ 的逆对 $z$ 有显式解
$$
  H_0^{-1}z
       =\sum_{r=1}^m\sum_{j=0}^{2r-1}
             (-1)^j (L^{2r-1-j}\gamma_r)\boxtimes\eta^j\theta_{m-r}.
                                                                    \tag{4}
$$
乘回后中间各项相消，首项由 (2) 给出，末项因 $\eta^{2r}\theta_{m-r}=0$ 为零。因此若 $B$ 成立，(4) 代数。

反向将 (4) 乘指定 $\theta_{m-r}$ 后沿 $T$ 积分。不同长度的两份 $\theta$ 留下至少一份无配对的差，在交换相应两位置时变号，而 $\eta$ 不变，故积分为零。同一长度时只余 $j=2r-1$，且
$$
  \int_T\eta^{2r-1}\theta_{m-r}^2=(-2)^{m-r}(2r-1)!\ne0.
$$
逐个用同一份 (4) 的实际循环即可取回所有 $\gamma_r$。

## 三　把指定类装入一份真丛的顶陈类

在 $K_0(Y_0)$ 中取
$$
 \mathcal V=[\mathcal O_{\Delta}]\,
       \sum_{r=1}^m (1-[\mathcal O(-h_1)])^r
        \prod_{j=1}^{m-r}
          ([\mathcal O(-\eta_{2j})]-[\mathcal O(-\eta_{2j-1})]).
$$
$\mathcal O_\Delta$ 从 $M$ 拉回。由光滑闭嵌入的 Grothendieck–Riemann–Roch，$\operatorname{ch}(\mathcal O_\Delta)$ 从余维 $m$ 开始且首项为 $\Delta$。故 $\operatorname{ch}_{<k}(\mathcal V)=0$ 且 $\operatorname{ch}_k(\mathcal V)=z$。

写 $\mathcal V=[E]-[F]$，其中 $E,F$ 为同秩真丛。取一份足够大的扭以及满射
$$
                  \mathcal O(-aH_0)^N\twoheadrightarrow F
$$
核记为 $F'$。于是 $G=(E\oplus F')(aH_0)$ 秩 $N$，类为 $N+\mathcal V(aH_0)$，故由 Newton 恒等式
$$
                    c_k(G)=(-1)^{k-1}(k-1)!\,z .
$$
允许补平凡项，故可取 $N\ge k$。此步只用了已有的对角类、除子及普通丛消解。

令 $l=N-k$，另取 $T'=(\mathbf P^1)^{2l}$，超平面为 $t_i$，写
$$
 \nu=\sum_{i=1}^{2l}t_i,\quad u=\sum_{j=1}^l t_{2j-1},\quad
                  \theta=\prod_{j=1}^l(t_{2j-1}-t_{2j}).
$$
最终取
$$
       Y=Y_0\times T',\qquad H=H_0+\nu,\qquad
           U=G\boxtimes\mathcal O_{T'}(u),\qquad p=N-1.
$$
$\dim Y=2N-1$，$\operatorname{rk}U=p+1$。$l=0$ 时按点及空积解释。设
$\Gamma=H^{-1}c_N(U)$。因为 $\nu\theta=0$，将 $H\Gamma=c_N(U)$ 乘 $\theta$ 后向 $Y_0$ 推回得
$$
 H_0\operatorname{pr}_{0*}(\theta\Gamma)
       =\operatorname{pr}_{0*}\Big(\theta\sum_{a=0}^{N}
                                      c_a(G)u^{N-a}\Big)
       =(-1)^l l!\,c_k(G).                                          \tag{5}
$$
故 $\Gamma$ 代数蕴含 (4) 代数，继而得到 $B(Z,h)$。

反向若 $B(Z,h)$ 成立，第一节给各 $\psi_a$ 实际代数。此时 $Y$ 的总极化在每个硬 Lefschetz 位置的逆都由实际代数对应给出。为免误把 $\Gamma$ 的其它陈类项当作零，详述如下。按 (3) 逐份投到某一本原次数和某一串内位置；在串内从 $h^b P^a$ 移到 $h^c P^a$ 并对其余位置作零，由 $h_1^{m-a-b}h_2^c\psi_a$ 实现。各 $\mathbf P^1$ 因子也有这样的矩阵单位。
按每个位置的本原次数分组，乘 $H$ 为本原向量空间的恒等乘以这些有限位次表的有理矩阵。该矩阵在相应两端有硬 Lefschetz 逆，或直接在对应各串长度的射影空间乘积上取逆。故逆也由这些矩阵单位的外积作有理组合。特别 $\Gamma$ 代数。这证明了
$$
                 B(Z,h)\quad\Longleftrightarrow\quad
                              H^{-1}c_{p+1}(U)\in\mathcal A^p(Y).
$$
用第十一份 (2) 即得 (1)。

## 四　还未解决的单个几何问题

在上述构造中，$W$ 是一张真正已知的光滑子簇。要求额外找到的是某个消失于 $Y$ 的非零循环类。换言之，若能通过另一几何操作把 $W$ 的环境部分从它自身中去掉，且保留消失部分，即可沿 (5)、(4)、(3) 从该次成功取回初始 $Z$ 的所有 Lefschetz 逆。仅检验 $W$ 的读数含有非零消失部分无效，因为第十一份已对每个输入证明了这一点。这里尚无保证上述去除操作总是存在的方法。
