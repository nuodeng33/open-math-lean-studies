# 截面内的每份循环都给出有理混合霍奇提升，系数可逐点任取

这里的输入来自截面内部，提升的绝对分量由输入决定。结论对预先指定的霍奇方向仍有一个张成问题。最关键的几何工具是 [Nori 连通性定理，见 Voisin 定理 1](https://webusers.imj-prg.fr/~claire.voisin/Articlesweb/nori.pdf#page=1)。以下是手证推导，不主张已排除文献中等价结论。

## 1　不经过微分的有理提升

取 $X$ 光滑连通复射影，$\dim X=M=2n\ge4$，$L$ 很丰沛，$d$ 充分大。令 $S=|L^d|$。令 $T$ 为光滑连通准射影簇，$\varphi:T\to S$ 是光滑态射，像落在光滑截面开部。无需适当、无需纤维零维。令 $\mathcal Y_T\subset X\times T$ 为截面族，$\mathcal B\subset\mathcal Y_T$ 任一闭集。记 $H^j_{\mathcal B}$ 为带支撑上同调。用 [Otwinowska 第 0.1 节所列射影参数版本](https://arxiv.org/pdf/math/0403150#page=1)，有
$$
             H^k(X\times T,\mathcal Y_T;\mathbb Q)=0\qquad
                       (k\le 2(M-1)).
$$
也可局部缩到一张参数仿射图，再乘 $\mathbb G_m$ 恢复全部方程参数。这里 $M+1\le 2(M-1)$。于是由三元组的长正合列得到混合霍奇结构的**自然同构**
$$
 \boxed{\quad H^M(X\times T,\mathcal Y_T\setminus\mathcal B;\mathbb Q)
             \ \xrightarrow{\ \sim\ }\
                  H^M_{\mathcal B}(\mathcal Y_T;\mathbb Q).\quad}     \tag{1}
$$
其中左侧是对开部到总空间的映射取相对上同调，不要求此映射闭。可直接用上同调复形的锥。$M=2$ 不满足次数范围，不能在曲线的中间雅可比上套用此结论。

设 $Z_i$ 为 $\mathcal Y_T$ 中任意有限批有理余维 $n$ 循环，支撑均在 $\mathcal B$，在所用开集上平坦并与纤维限制相容。其带支撑基本类是纯型 $(n,n)$ 的有理向量。对每一份 $Z_i$，(1) 都给出一份唯一的全局有理混合霍奇向量，限制到纤维得到
$$
 e_{i,t}\in\operatorname{Hom}_{\rm MHS}
       (\mathbb Q(-n),H^M(X,Y_t\setminus B_t;\mathbb Q)),\qquad
               e_{i,t}\longmapsto(\lambda_i,\beta_{i,t}).
$$
这里 $\beta_{i,t}$ 是 $Z_{i,t}$ 的带支撑基本类，$\lambda_i$ 是绝对投影在 $H^M(X)$ 中的值。由于来自整体，它在连通 $T$ 上常值。取有变分的开集时，$e_i$ 平坦。以上无需 $\dim B_t$ 受限。每份循环可单独用它自己的支撑，随后自然映到并集。

## 2　这个固定的绝对分量已经有理代数

对给定的 $i$，在 $T$ 上切一份支配 $S$ 的不可约一般有限多截面，缩小成 $T'\to U\subset S$ 的次数 $r$ 有限 étale 覆盖。可取 $U$ 在一张仿射图内。将 $Z_i|_{\mathcal Y_{T'}}$ 取迹除以 $r$ 得到 $Z_U$。令 $\alpha_i\in H^M(X\times T)$ 为 (1) 中那份整体提升的绝对像，则
$$
            \alpha_i|_{\mathcal Y_T}=\operatorname{cl}(Z_i).
$$
在 $X\times U$ 上取迹除以 $r$ 后，$\alpha_i$ 变成 $\operatorname{pr}_X^*\lambda_i$。理由是 $\alpha_i$ 的权为 $M$，而所有 $j>0$ 时 $W_j H^j(U)=0$。后者来自光滑射影紧化 $S$ 的对应群，参数超平面类在仿射图内为零。因此
$$
                     p^*\lambda_i=\operatorname{cl}(Z_U)
                                \quad\text{于 }H^M(\mathcal Y_U).
$$
在完整关联 $\mathcal Y$ 上闭包 $Z_U$，按 $p:\mathcal Y\to X$ 的射影丛公式取其参数超平面幂零次项 $z_{i,0}\in\mathrm{CH}^n(X)_{\mathbb Q}$。该项的上同调类就是 $\lambda_i$，因为 $H^M(X\times U)\to H^M(\mathcal Y_U)$ 已由 Nori 单射。因而这是一份真正的原簇循环，直接由截面族中的循环取迹和闭包构造。不必知道支撑转回法的任一推前次数公式。

## 3　位置任意的复系数

设 $\dim B_t\le n-1$，在能作变分的开集上，取**任意一点** $t$。给出 $e\in F^n H^M(X,Y_t\setminus B_t;\mathbb C)$，映至
$$
                 (\lambda,\beta),\qquad
       \lambda\in H^{n,n}(X),\quad
                 \beta=\sum_i a_i\beta_{i,t},\qquad a_i\in\mathbb C.
$$
只要求这份向量的第二基本形式 $\theta_t e$ 在若干切向量上为零，所选切向量的参数像包含第 24 页的 $\Theta_d$ 模径向方向。因 $\varphi$ 光滑，可先固定这些方向再任取一批相应的切向量原像。于是
$$
                     \boxed{\lambda=\sum_i a_i\,\lambda_i .}        \tag{2}
$$
事实上，在该点减去 $\sum a_i e_{i,t}$，支撑分量消失。由 $H_{B_t}^{M-1}(Y_t)=0$，该差唯一来自闭相对 $F^n$ 提升，且一阶检验仍为零。第 24 页的单射即证。各 $a_i$ 只在这一点取值，无需给它们求导。若 $\lambda$ 有理，有理线性方程在复数域可解即在有理数域可解，故 $\lambda$ 已有理代数。给出的复提升未必是有理提升，但可以重新取有理系数构造一份。

特别，若固定 $\lambda$ 而 $(a_i(t))$ 随点任意改变，全部可行值只在固定有理矩阵 $(\lambda_i)$ 的同一个仿射纤维内变化。即使不连续，其任意两值之差也被这个矩阵消去。反之满足 (2) 的任一组系数都给出一份该点的一阶解。对重新选择的常系数甚至得到整体平坦的解。这里只说重新选择后的解平坦。

若 $Y$ 很一般，任一给定有理循环元组都能满足以上族的假设。用相对 Hilbert 概形、主化及光滑分层，删去所有不支配的像。剩余共同范围只需排除可数个真闭集。每份标记有一个光滑参数层经过它并向完整截面底光滑。若 $B_t$ 的有效最高维分量均已作为有理循环标记，$H^M_{B_t}(Y_t)$ 恰由各维数 $n-1$ 的分量基本类生成。此时无需预先猜 $\beta$，可直接把它作为不受限制的一批复未知量。

## 4　更大的支撑与有理霍奇边界

对任一很一般 $Y$ 以及 $B\subsetneq Y$，同一思路给每份
$$
              \beta\in \operatorname{Hom}_{\rm MHS}
                    (\mathbb Q(-n),H^M_B(Y))
$$
一份有理混合霍奇提升。此处无需 $B$ 的循环类能够张成全部边界霍奇类。给出细节，防止将霍奇边界直接当作已知代数循环。

沿相对 Hilbert 分层对带支撑群本身套用 [Brosnan–Pearlstein–Schnell 定理 1 及推论 2](https://arxiv.org/pdf/1002.4422#page=1)。在携带该向量的代数轨迹上再分层，避免不支配的像，使经过原标记的光滑层 $T$ 向 $S$ 光滑，$\beta$ 成为一份有理平坦霍奇向量。可以用余维分层、相对主化与相对开补集的直像锥保证实际换底及可容许变分。现在 $H^j_{B_t}(Y_t)$ 权至少 $j$，由光滑 $Y_t$ 的支撑对偶和射影 $B_t$ 的同调权即得。带支撑 Leray 谱序列 $(0,M)$ 项的权 $M$ 部分无入微分，所有出微分目标权至少 $M+1$，理由同 spread-II 的权论证。故可从 $W_M H^M_{\mathcal B}(\mathcal Y_T)$ 取原像。$\mathcal Y_T$ 光滑，该群没有更低权，纯极化结构分裂使原像可取有理霍奇向量。用 (1) 再限制回该点，得到所求提升。

若 $\dim B\le b$，该提升的绝对投影由 spread-I 至 III 支撑在原簇上维数至多 $b+1$ 的闭集。$b\le n$ 时给出有理代数类，较大边界仍应区分支撑与代数性。

## 5　原题的缺口

每个真实循环已经能独立产生一份有理混合霍奇提升。任意有限批的复权重不能扩大它们在原簇上张成的复线性空间，也不必通过连续或全纯权重来研究该空间。这个结论没有证明每个预定 $\lambda$ 都能从截面中选出若干份循环得到。它把可能的不足精确留在这些实际循环送回的绝对像能否张满，而没有把某个原类的投影要求藏入提升的定义。
