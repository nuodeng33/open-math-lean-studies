# 148　在固定射影空间上把任意有限批 Hilbert 局部环放进同一份稳定丛模空间

**结论。** 固定 $X=\mathbb P^d_\mathbb C$，$d\ge3$，极化 $\mathcal O_X(1)$。给定有限批余维至少二的闭子概形 $Z_i\subset X$，允许希尔伯特多项式不同，允许不光滑或非约化。存在具有**同一整 K 类**的秩 d 斜率稳定向量丛 $E_i$，行列式平凡，各 $i\ne j$ 时 $E_i\otimes E_j^\vee$ 也稳定。记这些丛所在的同一个稳定丛模空间为 M。对每个 i，存在非负整数 $b_i$ 和非规范的完备局部环同构
$$
        \boxed{\quad
        \widehat{\mathcal O}_{M,[E_i]}
                 \simeq
        \widehat{\mathcal O}_{\operatorname{Hilb}(X),[Z_i]}
                        [[u_1,\ldots,u_{b_i}]].\quad}                    \tag{1}
$$
这里保留了幂零信息。另可预先在输入中加入空子概形，便可保证同一 M 内还出现一处光滑点。本结论没有要求这些点在同一连通分支上。

固定 X，不再变形其极化或复结构。对任意凝聚层 F，记 $\mathcal D_F$ 为带中央同构标记的平坦变形的同构类函子，定义在剩余域为 $\mathbb C$ 的局部 Artin 复代数上。下文先给出一条自然的形式光滑映射，再说明表示它的环。

## 一　理想层精确保留嵌入变形

令 $I_Z$ 为 Z 的理想层。则 $\mathcal D_{I_Z}$ 等于 Hilbert 概形的对应局部函子。

给定 R 上的层变形 J。它有有限局部自由消解，逐次用足够负的线丛直和取满射核即可。每次核仍是 R 平坦层，特殊纤维消解到局部自由时总层也局部自由。因此 J 有行列式，其特殊纤维为 $\mathcal O_X$。因 $H^1(\mathcal O_X)=0$，这条行列式线在 $X_R=X\times\operatorname{Spec}R$ 上平凡。

设 $j:U_R\to X_R$ 是删去 Z 的开浸入。在其上 J 局部自由秩一，等于行列式。选与特殊纤维相容的行列式平凡化，得到
$$
           J\longrightarrow j_*(J|_{U_R})
                       \simeq j_*\mathcal O_{U_R}=\mathcal O_{X_R}.
$$
最后一步由 X 光滑、补集余维至少二及张有限维复代数 R 得到。中央映射在 U 上是原包含，故在 X 上仍为原包含。源和靶 R 平坦，于是本映射为单射且余核 R 平坦，见[138 第一节](../SpinCycle/138-lifting.md)。它的像不依赖行列式平凡化，因为不同选择只差单位。这给出自然嵌入变形。若本来就由闭子概形变形出发，其理想在 U 上也是平凡线，两份映射在那里只差一个可延拓的单位，故得到的全局理想仍是原来的理想。两种操作互逆。

## 二　先强制所有 K 类相同

写 $I_i=I_{Z_i}$。对所有足够大的 m，
$$
       \operatorname{Ext}^1(I_i,\mathcal O(-m))=
       \operatorname{Ext}^1(\mathcal O(-m),I_i)=0 .
$$
第一项由 Serre 对偶化为 $H^{d-1}(I_i(m-d-1))$ 的对偶，第二项为 $H^1(I_i(m))$。两条线丛之间的一次扩张也全零。

固定充分大的 m。$[\mathcal O(-m-j)]$，$0\le j\le d$，是整 $K_0(X)$ 的一组基，由射影丛公式再张线可知。写
$$
       [I_i]=\sum_{j=0}^d a_{ij}[\mathcal O(-m-j)],
              \qquad a_j=\max_i a_{ij} .
$$
给 $I_i$ 加上 $a_j-a_{ij}$ 份对应线丛。所有新层就有同一整 K 类。再加同一条充分负的线，令共同的一陈类被 d 整除。所得记为 $F_i=I_i\oplus N_i$，其中 $N_i$ 是负线直和。

此时
$$
                       \mathcal D_{F_i}\simeq\mathcal D_{I_i}.
$$
事实上所有不同项之间的一次 Ext 都为零，故由[139 第二节](../SpinCycle/139-visibility.md)跨小扩张的证明，带标记的变形总能拆开，且负线丛的变形平凡。若拆法不同，把第一种拆法的理想项包含后再投到第二种拆法的理想项，在中央为恒等，故是同构。这里拆分可始终与给定的中央分解相容。因而所恢复的同构类与选择无关，且与基变换相容。

## 三　一次取核给出形式光滑映射

取任意凝聚层 F，令
$$
              0\longrightarrow T\longrightarrow
                  \mathcal O(-n)^M\longrightarrow F\longrightarrow0,          \tag{2}
$$
其中 n 足够大，使
$$
             H^1(F(n))=0,\qquad
             \operatorname{Ext}^j_X(F,\mathcal O(-n))=0
                                  \quad (j=0,1,2).                           \tag{3}
$$
这里要求 $d\ge3$，从而 Serre 对偶后涉及的次数全为正。由 (2)、(3) 有

$$
   \operatorname{Hom}_X(T,\mathcal O(-n))\simeq(\mathbb C^M)^\vee,
   \qquad \operatorname{Ext}^1_X(T,\mathcal O(-n))=0 .
$$
后一式还用了 $H^1(\mathcal O_X)=0$。于是对任一 R 平坦变形 $T_R$，
$$
               W_R=\operatorname{Hom}_{X_R}(T_R,\mathcal O_{X_R}(-n))
$$
为自由 R 模，秩 M，其形成与 Artin 基变换相容。具体地，沿一步小扩张 $R\to R'$，由 $T_R$ 对 R 平坦，向特殊纤维层计算 Ext 可先限制 $T_R$。故 $W_R\to W_{R'}$ 满射，核是中央 Hom 张小扩张核。归纳提升中央一组基并比较长度即得自由性。任意 Artin 基变换再用自由模之间的中央同构核对。

因此有规范映射
$$
                  T_R\longrightarrow W_R^\vee\otimes_R\mathcal O_{X_R}(-n).
$$
中央正是 (2) 的左箭头，故为单射，余核 R 平坦。取余核给自然映射 $\mathcal D_T\to\mathcal D_F$。

它形式光滑。设给定 $R'$ 上 T 的变形及 R 上 F 的变形，使其在 $R'$ 上相容。给 $W_{R'}^\vee$ 选定抬升中央标记的基并选同构，将 $R'$ 上的满射识别成 (2) 的一份变形。因 $H^1(F(n))=0$，这些有序截面可以全部提升到 R 上已给定的 F 变形，仍为满射。取核得到所需的 T 变形。由中央 Hom 同构及自由性，这个新满射的源正是该核的规范 Hom 对偶张线，因此恢复的 F 正是指定的变形。此处 F 无须简单，亦无须局部自由。

## 四　终点同时取得指定秩和稳定性

对所有 $F_i$ 重复第三节。每一步 n 取 d 的充分大倍数并对各 i 通用，M 取得共同足够大。各步同一整 K 类和一陈类被 d 整除都保留。经过 d 步后，所有中项核都已局部自由。再取一次，让 M 等于当前共同秩加 d，一般截面处处满射。于是新核秩 d，张同一条线调行列式至平凡，记为 $B_i$。张固定线对变形函子给同构。

最后按[134](../SpinCycle/134-kernels.md)取 t 充分大，用
$$
              E_i=\ker(\mathcal O^{2d}\twoheadrightarrow B_i(t))(t)
$$
同时保证全部稳定性。此步退扭后仍是 (2)，并可要求 (3)。各 $E_i$ 有完全相同的整 K 类。组合上面的形式光滑映射，得到
$$
                 \mathcal D_{E_i}\longrightarrow
              \mathcal D_{I_i}\simeq
              \widehat{\operatorname{Hilb}(X)}_{[Z_i]}                \tag{4}
$$
形式光滑。这里的形式光滑是对每一个小扩张都能提升兼容的变形，强于仅有切向满射。

## 五　从函子回到环

稳定丛简单，故 $\mathcal D_{E_i}$ 是稳定丛模空间在该点的完备局部函子。可由[简单层模空间上的标量 gerbe，命题 2.5](https://arxiv.org/pdf/2306.04317#page=5)核实。斜率稳定和局部自由都是开条件。局部 Artin 复环严格 Hensel，标量 gerbe 在此处可平凡化，且所有秩一自由模彼此同构。中央标记只差一枚可提升的非零标量，不会给同构类再添参数。

记 (4) 对应的完备 Noether 局部环映射为 $A\to B$。取相对余切空间 $\mathfrak m_B/(\mathfrak m_B^2+\mathfrak m_A B)$ 的基并提升到 $\mathfrak m_B$，得到满射
$$
                C=A[[u_1,\ldots,u_b]]\twoheadrightarrow B .
$$
它在绝对余切空间也是同构，因为 (4) 对对偶数满射，所以来自 A 的余切映射单射。先以该余切同构的逆定义 $B\to C/\mathfrak m_C^2$ 的 A 代数映射，再用形式光滑性沿每一级提升得到 $B\to C$。复合 $C\to B\to C$ 在余切空间可逆，故为满射，由 Noether 性为自同构。于是原来的 $C\to B$ 必为同构，证明 (1)。

若只问通常的光滑等价类型，可在 Hilbert 端加 $\mathbb A^{b_i}$ 的零点，再用[完备局部环同构给共同 étale 邻域](https://stacks.math.columbia.edu/tag/0CAT)。后续应用中直接保留 (1) 的环同构。
