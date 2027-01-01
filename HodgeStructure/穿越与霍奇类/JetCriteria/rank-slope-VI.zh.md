# 非半稳定也能切掉垂直部分　完整行列式首项控制厚度

沿 [第三页](./rank-slope-III.zh.md)。设 $X$ 光滑连通复射影，$E$ 椭圆曲线，$F$ 为 $X\times E\times\operatorname{Spec}A_m$ 上秩 $d$ 的实际丛，$A_m=\mathbb C[t]/t^m$，约化整类 $[F_1]=d$。**本页不作任何纤维半稳定假设。** 令 $\widehat E=\operatorname{Pic}^0(E)$，$Y=X\times\widehat E$。用归一化相对椭圆 Fourier–Mukai 反变换
$$
          K=\Psi^{-1}(F)\in\operatorname{Perf}(Y_m),
$$
约定 $\Psi(k_\alpha)=L_\alpha$ 是相应零度线丛。对两项等秩丛表示 $K=[A\xrightarrow D B]$，$B$ 在零次，取行列式截面
$$
        \theta=\det D,\qquad
        s=\max\{0\le i\le m:\theta\in t^i(\det B\otimes\det A^{-1})\}.
$$
$K$ 总有这类表示，沿椭圆曲线先取充分正除子及限制正合列，然后推前并移位即可。行列式理想也是 $\mathcal H^0(K)$ 的第零 Fitting 理想，故 $s$ 不依赖选择。$s=0$ 对应存在一根半稳定椭圆纤维。关键是允许 $s>0$。

**工作手证。** 设 $s<m$，置 $\ell=m-s$。则 $K$ 在 $Y_\ell$ 上的整 $K_0$ 类可以由一份真实相干层 $S$ 表示。它对 $A_\ell$ 平坦，受一份与 $X$ 无关的 $\widehat E_\ell$ 上度 $d$ 的相对有效除子 $Z$ 所杀，具体是 $\mathcal I_Z S=0$。不要求 $S$ 对 $X_\ell$ 平坦。

令 $d_*$ 为 $Z$ 的约化参数纤维 $Z|_{t=0}$ 在单个谱点的最大长度。由下一页的消解与秩界，
$$
 \boxed{\quad s+j d_*\le m,\quad 1\le j<m-s
                   \quad\Longrightarrow\quad D_j(F)\in A^p_\mathbb C(X).\quad}       \tag{1}
$$
特别即使所有闭纤维均不半稳定，若 $d\ge2$ 且首项读数超出复代数张成，则整份 $\theta$ 在 $t$ 上至少被 $t^{m-d+1}$ 整除，右端指数为正时如此。本页不把 $\theta\equiv0$ 当成可以除掉的有限阶零点。

## 一　首个非零系数给一个固定的有限除子

约化后 $[K_1]=d[\mathcal O_{X\times\{0\}}]$，故
$$
                   (\det K)|_Y\simeq\mathrm{pr}_{\widehat E}^*
                                               \mathcal O_{\widehat E}(d\cdot0).
$$
在 $Y_\ell$ 上，$\theta/t^s$ 是 $\det K$ 限制的一份良定义截面。它在 $t=0$ 非零且来自 $\widehat E$，因 $X$ 连通射影无非常数正则函数。其零集为一份对 $X_\ell$ 有限平坦的度 $d$ 除子。可由相对 Cartier 除子的平坦判据及适当准有限性看出，或在每个闭层零点用幂零底的逐次首一除法。

更具体地，在闭层一个重数为 $d_i$ 的零点取参数 $z$。模 $t$ 时局部方程乘单位后是 $z^{d_i}$。逐层把误差除以 $z^{d_i}$，将高次商并入单位，低次余数给出首一多项式的修正，唯一得到
$$
                 f_i(z)=z^{d_i}+a_1 z^{d_i-1}+\cdots+a_{d_i},
                                   \qquad a_\nu\in t\mathcal O_{X_\ell}.
$$
换局部方程只乘单位，唯一性使系数粘合。因 $\Gamma(X_\ell,\mathcal O)=A_\ell$，这些系数都是参数常数。$z^{\ell d_i}$ 在商中为零，形式参数正好只用有限邻域。各个互异闭点上的这些方程给出与 $X$ 无关的 $Z$。

## 二　局部只留 $t^s$ 倍的像

置
$$
                    S=t^s\mathcal H^0(K)
$$
并看成 $Y_\ell$ 上的层。局部提升矩阵到 $Y\times\mathbf A^1_t$ 上邻近 $t=0$，任取提升并写
$$
              \det \widehat D=t^s f,\qquad f|_{t=0}\ \text{为非零因子}.
$$
有此性质因 $\ell>0$。$\widehat D$ 单射。记 $M=\operatorname{coker}\widehat D$。伴随矩阵诱导单射
$$
                M\ \hookrightarrow\
                       (\mathcal O/(t^sf))^{\oplus \operatorname{rk}B}.
$$
确实若 $\operatorname{adj}(\widehat D)y=t^sf\,x$，乘 $\widehat D$ 再消去非零因子 $t^sf$ 即得 $y=\widehat D x$。

故 $t^s M$ 嵌入 $(\mathcal O/(f))^{\oplus\operatorname{rk}B}$，于是被 $f$ 杀掉且乘 $t$ 单射。在离散赋值环 $\mathbb C[t]_{(t)}$ 上即平坦。普通余核与非导出限制交换，故
$$
           S=t^sM/t^m M=(t^sM)/t^\ell(t^s M).
$$
这证明了 $S$ 被 $Z$ 的理想杀掉及对 $A_\ell$ 平坦。因 $Y$ 光滑，$S$ 是 $Y_\ell$ 上完美对象，可取局部有限自由消解，逐核保持参数平坦，在闭层做满 $\dim Y$ 步后末核局部自由，再由平坦局部判据提升。

## 三　为何整 $K_0$ 类也保留

当 $s=0$，上面的 $\widehat D$ 模 $t^\ell$ 仍单射，立即有 $K\simeq S$。设 $s>0$。在 $Y\times\mathbf A^1_t$ 上记闭浸入 $i_a:Y_a\hookrightarrow Y\times\mathbf A^1_t$，置
$$
       Q=\mathcal H^0(K)/t^s\mathcal H^0(K),\qquad
       K_\ell=K\otimes_{A_m}^{\mathbf L}A_\ell .
$$
$Q$ 是 $Y_s$ 上的层。取自然映射
$$
 R=Li_\ell^*i_{m,*}K\ \longrightarrow\
 U=Li_\ell^*i_{s,*}Q .                                                \tag{2}
$$
主张它经自然箭头 $R\to K_\ell$ **唯一分解**。以下在有界导出范畴中检验。

令 $J$ 为 $R\to K_\ell$ 的同伦纤维。逐项对 $A,B$ 作导出限制时，除零次普通限制外，负一次为乘 $t^\ell$ 的核 $t^{m-\ell}A,t^{m-\ell}B$。因此 $J$ 只在 $[-2,-1]$ 上有上同调，$\mathcal H^{-1}(J)$ 是 $t^{m-\ell}B$ 的商。$U$ 只在 $[-1,0]$，故 $J\to U$ 只需查负一次。由 (2) 的构造，负一次由 $t^{m-\ell}B\to Q$ 诱导，因 $m-\ell=s$ 而为零。又 $\operatorname{Hom}(J[1],U)=0$，即得所需唯一性。此处还可逐项比较截断三角，先在 $B$ 上证消失，$\mathcal H^{-1}(J_B)\twoheadrightarrow\mathcal H^{-1}(J)$ 即足。

取所得 $K_\ell\to U$ 的同伦纤维。在第 2 节的局部提升上，$R$ 的源有从 $Li_\ell^* M$ 进来的自然箭头，因 $[\widehat A\to\widehat B]$ 是 $M$ 的局部自由消解，其复合到 $K_\ell$ 是标准同构。故分解箭头在局部就是 $M\to Q=M/t^sM$ 的导出限制。其纤维只在零次，且为 $S$。

为确认这些局部识别整体粘合，注意零次自然投影
$$
         \mathcal H^0(K_\ell)\ \longrightarrow\
              \mathcal H^0(U)=Q/t^\ell Q
$$
的核未必等于 $S$，因此不能只靠这个投影识别全局层。需要另一步，见下节。

## 四　全局识别与消去垂直项

记 $W=\operatorname{fib}(K_\ell\to U)$，$V=\operatorname{fib}(R\to U)$。用第 3 节的分解，有正合三角
$$
                      J\longrightarrow V\longrightarrow W\longrightarrow J[1].
$$
因 $J$ 只在负次，$\mathcal H^0(V)\simeq\mathcal H^0(W)$。另一方面 $V$ 正是
$$
             Li_\ell^*\operatorname{fib}(i_{m,*}K\to i_{s,*}Q).
$$
括号内只在非正次，零次为 $t^s\mathcal H^0(K)$ 的推前，已被 $t^\ell$ 杀掉。因此其导出限制的零次正是整体 $S$。结合局部计算给出的其他次数全消失，得到 $W\simeq S$。这同时避免了任何全局矩阵在 $t^m$ 以外的延拓假定。

最后 $\left[i_{s,*}Q\right]=0$ 于光滑 $Y\times\mathbf A^1$ 的整 $K_0$。按 $t$ 的幂作有限过滤，每份商都是 $i_{1,*}Q_j$，由同一份 $Y$ 上完美层 $Q_j$ 的常值拉回之间乘 $t$ 的两项复形给出，类为零。因此 $[U]=0$。三角遂给
$$
                      \boxed{\ [K_\ell]=[S]\quad\text{于整 }K_0(Y_\ell).\ }
$$
读数仍需处理这份 $S$ 可能沿 $X_\ell$ 不平坦的问题，见下一页。
