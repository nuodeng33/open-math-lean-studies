# 有界维线性系的中次连通性，及边界系数的固定有理核

本页给第 24 页的反对称微分问题一个手证。这里只要求代数底向一份有界维线性系光滑，无须向完整参数空间光滑。先证一个中次连通性结论，再把每个几何边界逐份提升。关键是完整闭相对变分的前两项正合性。第二基本形式的反对称微分正是第二项的核条件。第 5 节另给一个不通过非适当底滤过比较的证明，以供分开审阅。

## 1　线性系

$X$ 光滑连通复射影，$\dim X=M=2n\ge4$，$L$ 很丰沛。令 $S_b=H^0(X,L^b)$，$K_b=H^0(X,K_X\otimes L^b)$。令 $N=2n+1$，取 $x_1,\ldots,x_N\in S_1$ 无公共零点。固定正整数 $q$ 满足
$$
                    (n-1)q>N .
$$
对 $a$ 充分大取 $d=qa$，令
$$
      W_d=\left\langle x^{a\alpha}:\alpha\in\mathbb N^N,\
                   |\alpha|=q\right\rangle\subset S_d,\qquad
      \dim W_d=\binom{2n+q}{q}.                                   \tag{1}
$$
最小选择在 $n=2$ 为 $q=6$，在 $n=3,4$ 为 $q=4$，在 $n\ge5$ 为 $q=3$。$x_i$ 给到 $\mathbb P^M$ 的有限满射，因为拉回 $\mathcal O(1)$ 充足。故 (1) 中单项式线性无关。

**结论。** 取任意 $F_0\in S_d$，$A=F_0+W_d$。设 $T$ 为光滑准射影簇，$T\to A$ 为光滑态射，像落在光滑截面开部。令 $Y_t=V(F_t)$，$\mathcal Y_T\subset X\times T$ 为这族截面。则
$$
                H^M(X\times T,\mathbb Q)\ \xrightarrow{\sim}\
                         H^M(\mathcal Y_T,\mathbb Q).               \tag{2}
$$
同样地，对任意闭集 $\mathcal B\subset\mathcal Y_T$，
$$
              H^M(X\times T,\mathcal Y_T\setminus\mathcal B)
                    \ \xrightarrow{\sim}\ H^M_{\mathcal B}(\mathcal Y_T).
                                                                     \tag{3}
$$
二者均为有理混合霍奇结构同构。$W_d$ 可换成相同维数的一般子空间，或在保留大次数条件时采用第 2 节那两项正合性成立的任一无基点子空间。本页只说中次和 (3)。[Otwinowska 定理 1 后的推论](https://arxiv.org/pdf/math/0403150#page=3) 给接近完整线性系的态射更广的次数范围。这里的参数数目固定，完整参数空间中余维与 $d^{2n}$ 同阶，因而不能直接代入其余维界。

## 2　稀疏方程的乘法与关系

固定常数 $s\ge0$。对 $p=n,\ldots,M+1$，$a$ 足够大时有
$$
 \begin{split}
 W_d K_{(p-1)d-s}&=K_{pd-s},\\
 \wedge^2 W_d\otimes K_{(p-1)d}
     \longrightarrow W_d\otimes K_{pd}
     \longrightarrow K_{(p+1)d}&\longrightarrow 0
                                  \quad\text{正合}.                 \tag{4}
 \end{split}
$$
只需对有限多个 $s$ 同时作此要求，包括 $0$ 以及下面的固定扭转。所有条件对 $W_d$ 开，因为是有限个具体矩阵的秩条件。

先在 $R=\mathbb C[x_1,\ldots,x_N]$ 的任一固定移位 $R(-c)$ 上做。对次数为 $pd-s-c$ 的单项式 $x^\gamma$，记 $m_i=\lfloor\gamma_i/a\rfloor$。有
$$
        |m|\ge pq-N+(N-s-c)/a\ge q
$$
对充分大 $a$ 成立。因而可取 $0\le\alpha\le m$，$|\alpha|=q$，得到第一式。第二行末箭头同理满射。

在第二行中间，对总次数 $(p+1)d-c$ 的每个单项式分开算。此时
$$
                |m|\ge(p+1)q-N+(N-c)/a,\qquad |m|\ge2q+1 .
$$
后一式使用整数性和 $(n-1)q>N$。中间项的每个分解由一个顶点 $\alpha\le m,\ |\alpha|=q$ 表示。乘法核由顶点差生成。若两顶点满足 $\alpha+\alpha'\le m$，它们的差就是一条 Koszul 关系。所有顶点在这种边下连通。先按逐单位从多余坐标转移到不足坐标可连通，保持上下界。每一次单位转移的两端满足 $|\max(\alpha,\alpha')|=q+1$。所以 $m-\max(\alpha,\alpha')$ 尚有总和至少 $q$，可在其下取总和 $q$ 的 $\gamma'$。经 $\gamma'$ 可改为两条 Koszul 边。如遇同点则相应差为零。由此得自由模上的中间正合。

最后 $K_\bullet=\bigoplus_{b\ge0}K_b$ 是 $R$ 上有限生成的分次模，可取固定有限齐次表示 $P_1\to P_0\to K_\bullet\to0$。乘法满射由 $P_0$ 传下。将一条中间关系提到 $W_d\otimes (P_0)_{pd}$ 后，其乘积来自 $(P_1)_{(p+1)d}$，再用 $P_1$ 上的乘法满射提到 $W_d\otimes (P_1)_{pd}$。相减后的关系在 $P_0$ 上已是零乘积，故是 Koszul 关系之和。传到 $K_\bullet$ 即得 (4)。这里不假设原簇的截面环无关系或 Cohen–Macaulay。

## 3　闭相对变分的前两项

令 $E^0_t=H^M(X,Y_t;\mathbb C)$，$\mathcal G^p=\operatorname{Gr}_F^p E^0$，$\theta$ 为其 Higgs 场。要证对每个 $p\ge n$
$$
 0\longrightarrow\mathcal G^p
       \xrightarrow{\theta}\Omega_T^1\otimes\mathcal G^{p-1}
       \xrightarrow{\theta\wedge}\Omega_T^2\otimes\mathcal G^{p-2}
                      \qquad\text{在前两处正合}.                    \tag{5}
$$
以下按单纤维证明。$p>M+1$ 前两处为零。

取一阶算子丛 $\mathcal D_L$，局部算子写成 $(V,b)$，作用于 $L$ 的局部系数为 $V(f)+bf$，作用于 $L^d$ 为 $V(f)+dbf$。用固定的 $s$ 使 $\mathcal D_L(s)$ 全局生成。取其生成截面 $D_j$，令 $g_j=D_jF\in S_{d+s}$，在 $X$ 上无公共零点，因为 $F$ 光滑且可取纯标量或任一切向量。对 $1\le k\le M$ 有
$$
 \mathcal G^k
   =\biggl(K_{(k+1)d}\Big/\sum_j g_j K_{kd-s}\biggr)^\vee .          \tag{6}
$$
具体地，$H_c^M(X\setminus Y)$ 与 $H^M(X\setminus Y)$ 完美对偶，故对面取 $\operatorname{Gr}^{M-k}_F$。对数截断由从次数 $r=M-k$ 起的极点复形 $\Omega_X^r((r-M+k+1)Y)$ 及其后各项计算。局部法向负权用 Euler 收缩消去。各正扭转项高阶上同调在大 $d$ 时消失。顶次取商时去掉低一阶极点和 $d_{\mathrm{dR}}(\eta/F^k)$，$\eta\in H^0(\Omega_X^{M-1}(kd))$。对数谱序列的退化保证截断的超上同调单射到总上同调。后者最高极点分子为 $-k\,dF\wedge\eta$，按模 $F$ 理解。$D_j$ 的符号生成 $T_X(s)$，任一 $\eta$ 在高次由相应收缩与 $K_{kd-s}$ 的乘积给出。标量算子同样给出 $F K_{kd}$，因为 $\mathcal D_L(s)$ 的生成映射核是固定层，高次截面仍满射。这样得 (6)，不需要在原簇上选择分次切丛的全局劈裂。$\mathcal G^0$ 只需知道对面由 $K_d$ 满射，直接用同一截断起点 $M$ 即得。

对 $k=M+1$，(6) 右侧也是零。取 $M+1$ 个 $g_j$ 的一般线性组合，无公共零点。其 Koszul 复形张量 $K_X((M+2)d)$，所有项相应扭转均至少 $d-(M+1)s$，故取全局截面仍正合。

在 (6) 的对偶分子记法下，$\theta_v$ 是乘以 $G=d\varphi(v)\in W_d$ 的对偶乘一个仅依赖 $k$ 的非零常数。可从对补集周期 $\omega/F^k$ 沿 $G$ 求导得到，系数为 $\pm k$。用 (4) 的满射立即得 (5) 的第一处。也得到对 $k=n-1$ 的单射。

设 $\phi\in\Omega^1_T\otimes \mathcal G^{p-1}$ 落在第二个箭头的核。给出所有切向量 $v,w$，令 $G=d\varphi(v), H=d\varphi(w)$。则
$$
               \phi_v(H\eta)=\phi_w(G\eta)
                           \qquad(\eta\in K_{(p-1)d}).
$$
若 $v$ 垂直，右侧为零，由 (4) 乘法满射知 $\phi_v=0$。于是 $\phi$ 在该点下降到 $W_d$。由中间正合性，存在唯一 $\psi\in K_{(p+1)d}^\vee$ 使 $\psi(G\eta')=\phi_v(\eta')$ 对所有 $\eta'\in K_{pd}$ 成立。由于 $\phi_v$ 消去 $\sum_j g_j K_{(p-1)d-s}$，故 $\psi$ 消去
$$
             \sum_j g_j W_d K_{(p-1)d-s}=\sum_j g_j K_{pd-s}.
$$
由 (6) 得 $\psi\in\mathcal G^p$，除以非零标量即为原像。$p=M+1$ 时该原像只能为零。证明了 (5)。

## 4　中次连通性

令 $\mathrm{DR}(E^0)$ 从次数零开始，$F^n$ 子复形在第 $i$ 项为 $\Omega_T^i\otimes F^{n-i}E^0$。其有限滤过的分次复形就是 (5) 及后续项。因而
$$
                    \mathbb H^i(T,F^n\mathrm{DR}(E^0))=0
                              \qquad(i=0,1).                        \tag{7}
$$
非适当底上只用真正霍奇滤过包含于上述朴素滤过，不主张两者相同。取 $T$ 的光滑射影紧化，补集为简单正规交叉除子，开嵌入 $j$ 是仿射的。对可容许变分的混合霍奇模取 $j_*$，在紧化上是混合霍奇模，限制回 $T$ 仍是原来的滤过联络。推至一点的射影严格性给出真正 $F^n$ 中的类由紧化上的滤过 de Rham 复形表示，限制回 $T$ 得到 (7) 左侧的代表。这里将左模的移位与滤过统一还原成以上从零开始的变分记法。可核 [Schnell 综述第 27–28 节](https://arxiv.org/pdf/1405.3096#page=38) 与 [Saito 关于直像与权的说明](https://arxiv.org/pdf/1605.00435)。

因此 $F^n H^i(T,E^0)=0$ 对 $i=0,1$ 成立。$E^0$ 只有权 $M-1,M$，故 $H^i(T,E^0)$ 权至少 $M-1+i$。任何非零有理纯分次都必有某一霍奇分量首指标至少为 $n$，与上述消失矛盾。得
$$
                      H^0(T,E^0)=H^1(T,E^0)=0.                     \tag{8}
$$
闭相对 Leray 中低于 $M$ 次的纤维群由弱 Lefschetz 消失。故 $H^M(X\times T,\mathcal Y_T)=0$，且 $H^{M+1}(X\times T,\mathcal Y_T)$ 到相应纤维群的全局截面单射。并不需要后一群消失。每个纤维 $H^M(X)\to H^M(Y_t)$ 由弱及硬 Lefschetz 满射，故从 $H^M(\mathcal Y_T)$ 或从 $H^M_{\mathcal B}(\mathcal Y_T)$ 出发的相对连接映射在每个纤维为零，因而全局为零。两条长正合列给出 (2)、(3)。

## 5　对小边界直接作反对称微分

当 $\dim B_t\le n-1$，可不用第 4 节独立证明以下提升结论。取各群都形成变分的共同代数开集。因 $H^{M-1}_{B_t}(Y_t)=0$，有变分短正合列
$$
                     0\to E^0\to E\to H^M_{B_t}(Y_t)\to0,\qquad
               E_t=H^M(X,Y_t\setminus B_t).
$$
取任一平坦有理霍奇边界 $\beta$，例如截面内一个有理循环族的基本类。按严格性局部全纯取 $e\in F^n E$ 提升。初始 $\nabla e$ 落在 $\Omega^1\otimes F^{n-1} E^0$。若已落在 $\Omega^1\otimes F^{p-1} E^0$，由 $\nabla^2=0$，其首个分次恰满足 (5) 的核条件。故可减去一份局部 $F^p E^0$ 截面使导数提高一层。迭代 $p=n,\ldots,M+1$ 得到局部平坦 $F^n$ 提升。由 (5) 第一处，局部平坦 $F^n E^0$ 截面只能为零。因而各份提升唯一并拼合。

由变分固定部分的有理混合霍奇结构，$H^0(T,E^0)$ 的 $F^n$ 为零，权至少 $2n-1$，故其本身为零。于是拼合出的平坦解是唯一的复平坦解，来自有理线性方程的唯一解，自动有理。又由混合霍奇结构严格性，固定部分到边界固定部分单射，$\beta$ 的权为 $M$，原像就是有理霍奇向量。这个论证避开了对未知 $\beta(t)$ 求导，改为独立地对每一份固定边界解出平坦提升。

## 6　如何从系数变化回到原簇

将第 25 页的迹与闭包逐项应用到这里的仿射族。其完整关联紧化为参数 $[s:H]$ 下 $sF_0+H=0$，仍是 $X$ 上的射影丛，因 $W_d$ 无基点。基底稠密开集 $U\subset A$ 的全部正次最低权为零。对每个代数循环族，从 (3) 得到的固定绝对投影 $\lambda_i$ 就是取迹、闭包后参数超平面幂零次项的原簇代数类，由 (2) 确定其唯一性。

当 $\dim B_t\le n-1$ 时，任一标记上的复数系数 $a_i$ 与一阶解 $e$ 只要投到 $(\lambda,\sum a_i\beta_i)$，$\lambda$ 为 $(n,n)$ 且 $\theta e=0$，即有 $\lambda=\sum a_i\lambda_i$。逐点权重变化被限制在一个固定有理核里。输入不必有理，参数个数对 $d$ 有统一上界。若 $\lambda$ 本身有理，则有有理代数实现。这里仍缺任意给定原类都能进入这些固定像的证明。
