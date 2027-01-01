# 把同长块反向压缩为一份更小的丛　精确系数公式

主线 W1332 从更高层作有限平坦转移，在约化层制造常长 Jordan 块。本页**不假设**输入来自该转移，给出任意这种约化型的反向公式。设 $X$ 是复光滑连通射影簇，$B_2=\mathbb C[t]/t^2$，$a\ge1$。取 $X_{B_2}$ 上的实际丛 $R$ 和全局自同态 $U$，其约化 $U_0$ 在 $R_0$ 的每点上只有长度 $a$ 的 Jordan 零块，重数 $d$。

令 $A_a=\mathbb C[z]/z^a$。以 $z=U_0$ 使 $R_0$ 成为 $X_{A_a}$ 上的一份秩 $d$ 丛 $P$。这是因为可在底的每一点提升一组链首，得到局部基。又 $U^a$ 被 $t$ 整除，记
$$
          V=(U^a/t)\bmod t\in\operatorname{End}_{X_{A_a}}(P).
$$
该记号的内在含义是经同构 $tR\simeq R_0$ 取 $R_0\to tR$。它与 $U_0$ 交换，不要求幂零。

**工作定理。** 对每个 $p\ge0$，采用主线 W1331 的 $X$ 方向 Atiyah 迹，
$$
      \boxed{\qquad [t]C_p(R,U)=[z^{a-1}]C_p(P,V).\qquad}             \tag{1}
$$
所取右端完全由约化丛、约化算子及一个首阶缺额 $V$ 决定。没有额外乘 $a$，即使 $U^a$ 在更高层不为零也只需先限到双数。

## 一　选择一个保持约化算子的光滑微分算子

在复解析空间上作 Dolbeault 计算。过渡到解析层只为算普通层上同调。每个微分项与局部 Artin 环的张量都仍由适当 GAGA 比较。取 $H=P/zP$。选光滑分裂 $H\to R_0$ 并逐次作用 $U_0$，得到光滑识别
$$
                  R_0\simeq H\otimes_\mathbb C A_a.
$$
这一步不要求全纯分裂。再选光滑 $B_2$ 线性识别 $R\simeq R_0\otimes B_2$。于是全纯结构与算子可写为
$$
  \overline\partial_R=\overline\partial_0+t\beta,\qquad
  U=J+tT,\qquad J=U_0 .
$$
$J$ 是沿 $A_a$ 的移位，$T$ 只是光滑自同态。取 $H$ 上 Chern 联络的 $(1,0)$ 部分 $D$，常值延伸到上述两份光滑丛。由此
$$
               D^2=0,\qquad [D,J]=0 .
$$
写 $F=[D,\overline\partial_0]$。因 $J$ 全纯且 $D$ 保持它，$[F,J]=0$。故 $F$ 作为 $A_a$ 线性矩阵正给出 $P$ 沿 $X$ 的 Atiyah 代表，在大丛上则给出 $R_0$ 的代表。$[D,F]=0$ 来自 $D^2=0$。下文所有联络交换子均取分次符号，Atiyah 的共同常数与符号在等式两边相同。此计算也可从局部全纯基上的 $(1,0)$ 联络矩阵取 $\bar\partial$ 验证。

## 二　所有额外变形项按一次微分同时消失

大丛的代表为 $F+t[D,\beta]$。$p!$ 倍左端在系数 $t$ 的形式代表是
$$
             \operatorname{Tr}(T F^p)+
                   \sum_{i=0}^{p-1}
                  \operatorname{Tr}(J F^i [D,\beta]F^{p-1-i}).
$$
其中 $\operatorname{Tr}$ 取 $ad$ 行的迹。和式每一项等于普通
$$
                 \partial\operatorname{Tr}(J F^i\beta F^{p-1-i}).
$$
还需证明第一项给出同一份闭的 Dolbeault 类。为此注意
$$
                    V=\sum_{i=0}^{a-1} J^i T J^{a-1-i}.             \tag{2}
$$
对任一与 $J$ 交换的矩阵值形式 $B$，
$$
           \operatorname{Tr}(T B)
               =[z^{a-1}]\operatorname{tr}_{A_a}(V B).              \tag{3}
$$
把右边看作作用在 $z^0 H$ 后取 $z^{a-1}H$ 的对角块迹。代 (2)，把 $B$ 交换至 $T$ 右侧，第 $i$ 项恰好是 $TB$ 的第 $a-1-i$ 个等高对角块的迹，求和即得 (3)。

取 $B=F^p$，式 (3) 的右边 $\bar\partial$ 闭，因为 $V$ 全纯。故上面所余的普通 $\partial$ 恰当和本身为 $\bar\partial$ 闭。由紧 Kähler 上的 $\partial\bar\partial$ 引理，它为 $\bar\partial$ 恰当，亦可直接用调和投影消去。于是得 (1)。这里没有把普通 $\partial$ 恰当自动当作 $\bar\partial$ 恰当；关键是先用 (3) 确认闭性。

## 三　即时可用的后果

* 若 $U^a=0$ 于双数层，读数严格为零。若 $a\ge2$ 且 $V$ 为常数多项式 $f(z)$ 乘恒等，则由 W1332 的沿底陈特征恒定性，右边为 $[z^{a-1}]f(z)\operatorname{ch}_p(H)$。允许 $P$ 按一批广义特征子丛分解后分别用此条件。
* 若 $P$ 本身是 $H$ 的常值变形，可在右边只对 $\operatorname{End}(H)$ 中 $V$ 的 $z^{a-1}$ 项用广义特征分解，所得必为复代数。若 $V$ 在 $P$ 上的各特征值均为常数、其幂零部分每个幂的像和余核都对 $A_a$ 平坦，同样可沿此层过滤，把带幂零算子的迹消掉。
* 特别 $a=2$ 时，将 $V$ 在 $P$ 上按一般常数特征值作分解，是另一份双数丛问题。若 $\mathcal S(P,V-\lambda)$ 在各广义特征子丛上成立，用 [I](./twisted-I.zh.md) 的共同半稳定性即给代数方向。与 [II](./twisted-II.zh.md) 不同，(1) 不预设转移来源。
