# 允许支撑恰到临界面，只要约化对象真的从该平面推来

沿 129 的 $B,Q,D,p,m$ 及极大线性空间 $\Lambda=\mathbf P^{r-1}\subset D$。写
$$
        i:B\times\Lambda\hookrightarrow B\times D,\quad
        I=\mathcal O_D(-1),\quad
        Q=\{\textstyle\sum x_i y_i+w^2=t^2\},\qquad
        \Lambda=\{y_i=w=t=0\}.
$$
以下 $(-1)$ 一律为辅助扭转。

**工作定理，手证待独审。** 给任意 $F\in\operatorname{Perf}(B\times mD)$。若其导出约化 $E$ 在 $B\times D$ 上满足
$$
                       E\simeq i_*C,\qquad C\in\operatorname{Perf}(B\times\Lambda),
                                                                    \tag{1}
$$
则 $j_p(F)\in A^p_\mathbb C(B)$。贝蒂有理时即得实际有理代数循环。这里允许 $C$ 为任意多层复形，也不要求 $F$ 本身从某一线性空间推来。

129 对每份允许的读数都得到一份沿 $\Lambda$ 支撑的完美类。式 (1) 限制的是**对象**，整群约化为零不能自动保证 (1)。本页算出对象真正来自该面时发生的降维。

## 1　只保留一枚法向权

普通读数只需 $2D$，故先导出限制到此。沿 131 记变形类
$$
              v_F\in V=\operatorname{Hom}_{B\times D}(i_*C,i_*C(-1)[1]).
$$
取作用 $a_s[x:y:w:t]=[s x:s^{-1}y:w:t]$。它保持 $\eta$，因为作用连通，故 $j_p(a_s^*F)=j_p(F)$。在 $\Lambda$ 上给 $C$ 平凡作用，$I$ 的线性化取 $t$ 的余法线。故拉回的变形类即 $a_s$ 作用于 $v_F$ 的像。按 131，普通读数只见 $V$ 的零权投影。具体可对足够大阶的单位根平均，因 $V$ 是有限维代数表示，恰能删去所有非零权。

有
$$
                         \dim V^0\le\dim\operatorname{End}(C).      \tag{2}
$$
对源用伴随 $Li^* i_* C$。该对象有有限过滤，分次为 $C\otimes\wedge^j N^*_{\Lambda/D}[j]$。可用核 $L(i\times i)^*\mathcal O_{\Delta_{B\times D}}$ 的普通截断。该核在 $-j$ 次的上同调是 $\Delta_{B\times\Lambda,*}\wedge^j N^*_{\Lambda/D}$，局部对角 Koszul 解消中法向坐标相减的项限制后恰为零，剩下的项解消小对角。先在核上截断再作用到 $C$，不假设导出自交是各分次的直和。核的作用等于 $Li^*i_*C$，可先以一侧闭浸入限制对角为图，再用沿另一侧的投影换底。
在 $x_j\ne0$ 片上，$w/x_j$ 的拉回权为 $-1$，各 $y_i/x_j$ 权为 $-2$，余法线中后一组有一条关系。故每个 $j\ge2$ 的分次权至多 $-2$，而 $j=0$ 权为零。靶 $C(-1)[1]$ 权为 $-1$，故零权 Hom 仅可能由 $j=1$ 中 $w$ 方向的 $C(-1)[1]$ 给出，得到 (2)。这里用的是代数环面取不变量正合，移位对权没有影响。

## 2　用一个参数的图取满上界

令 $\Lambda_2$ 是坐标 $[x:t]$ 中 $t^2=0$ 的平面加厚，有自然投影至 $\Lambda$。在一条仿射直线上以 $z$ 为坐标，取图
$$
                y_i=0,\qquad w=zt
$$
给出的闭浸入 $g:\Lambda_2\times\mathbb A^1\to 2D\times\mathbb A^1$。它为正则浸入。确实 $x_j\ne0$ 上先解掉 $y_j$，再置其余 $y_i$ 为零及 $w=zt$，是相继消去自由坐标。与 $D$ 的方块 Tor 无关，因为图环沿 $\mathbb C[t/x_j]/((t/x_j)^2)$ 平坦。

给 $A\in\operatorname{End}(C)$，在 $B\times\Lambda\times\mathbb A^1$ 上置
$$
               C_A=\operatorname{Cone}(z-A:C[z]\to C[z]).
$$
沿 $z$ 推前由常数项给出 $C\simeq R\mathrm{pr}_* C_A$，且 $z$ 的作用为 $A$，详见 118 第一节。将 $C_A$ 沿 $\Lambda_2\to\Lambda$ 拉回，再沿图推前并遗忘 $z$，得到 $F_A$。这是完美复形。因 $\operatorname{End}(C)$ 有限维，$C_A$ 的各层支撑在有限多个 $z=\alpha$ 的有限加厚上。按各广义特征值再用 $(z-\alpha)$ 幂过滤，每个子商来自 $B\times\Lambda$ 上相干层。这些层在光滑 $B\times\Lambda$ 上完美，拉回再沿单张正则图 $g_\alpha$ 推前仍是完美对象，故全体也完美。由上段 Tor 无关及仿射推前，$F_A$ 导出约化为 $i_* C$。它的连接 $v_A$ 具有零权，因图与作用相容，参数 $z$ 不动。

现给一份**线性**映射 $V\to\operatorname{End}(C)$，在 $v_A$ 上给回 $A$。在 $D$ 上限制到 $x\ne0$ 的开部，向 $\operatorname{Tot}(\mathcal O_\Lambda(1))$ 只保留 $x,w$，作导出推前。开部包含全部 $\Lambda$，此映射在每个 $x_j\ne0$ 片上是仿射投影。源、靶分别成为零截面 $k$ 推来的 $k_*C,k_*C(-1)[1]$。在 $Lk^*k_*C=C\oplus C(-1)[1]$ 的伴随下，只取第二项，即得线性映射。该分解由乘 $w$ 的两项 Koszul 解消，限制到零截面微分为零。

对图 $w=zt$，在上述两项解消中，连接的第二项为 $z$ 乘恒等。直接将约化生成元提到 $\mathcal O_{\Lambda_2}$ 的常数项，乘 $w$ 就得到 $zt$，在以 $t$ 标识的子层里系数为 $z$。这是沿 $\Lambda$ 线性的计算，先对结构层算再张任意 $C_A$，最后沿 $z$ 推前即可。统一取正向的 Koszul 连接约定，所得像为 $A$。故 (2) 必取等，每个零权连接都可由某一 $F_A$ 计算。按 131，原读数就是这一份的读数。

## 3　实际读数

记 $C_\alpha$ 为上述广义特征子层的过滤分次按原上同调次数取交错和，于 $K_0(B\times\Lambda)$。固定 $b_0\in\Lambda$，$C_\alpha|_{b_0}$ 表示沿辅助点导出限制。若 $\{y_i=0,w=t\}$ 属于正族，则
$$
                      j_p(F)=\tfrac12\sum_\alpha
                              \alpha\,\operatorname{ch}_p(C_\alpha|_{b_0}).
                                                                    \tag{3}
$$
反向定向时统一取负号。确实单个图的连接按 $\alpha$ 线性缩放，可用 131 或图上的乘 $w$ 计算。因此只须看 $\alpha=1$。这张图是整个线性空间 $L=\mathbf P^r\subset Q$ 与 $2D$ 的横截基变换。按射影丛公式，$K_0(B\times\Lambda)$ 由 $W\boxtimes\mathcal O_\Lambda(a)$ 生成。每个生成项拉到 $\Lambda_2$ 再推到 $2D$，就是 $W\boxtimes\mathcal O_L(a)$ 推到 $B\times Q$ 后的导出限制。没有额外 Tor，因 $t^2$ 在 $L$ 上为非零因子。其辅助陈特征第 $r$ 项是 $[L]$，低次皆零，反号系数为 $1/2$。这恰等于 (3) 的单项。加回各过滤商即证。

取 $C=W\boxtimes\mathcal O_\Lambda$ 且 $A=2\alpha I$ 可在二层得到任意 $\alpha\,\operatorname{ch}_p(W)$。直接和与移位均保持 (1)。故二层上这一批对象的普通读数**恰**是 $A^p_\mathbb C(B)$。这并未证明 129 的任意允许类有如此特殊的一份实现。
