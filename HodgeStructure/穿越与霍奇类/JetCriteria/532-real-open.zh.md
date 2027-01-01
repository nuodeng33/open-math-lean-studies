# 532　在原射影底的整个补集上算尽低次反号

沿[第 531 页](./531-real-punctures.zh.md)。记 $n=\dim Z=2N=4q+2$，$d=\dim\mathcal T=n-q=3q+2$，$U_0=\{g\ne0\}$，$g$ 为实很丰沛线丛 $H$ 的一份实截面。以下不要求 $g=0$ 光滑。令 $\overline{\mathcal T}$ 是 $\mathcal T$ 在 $Z$ 的约化闭包。

## 一　整份线性参数族

取充分大的 $l$，使
$$
                     R_0=g^{2l}P_0\in H^0(Z,H^{2l})
$$
沿 $Z-U_0$ 处处消失。因为 $P_0$ 仅在 $g$ 的零集可能有极点，增加 $l$ 可保留一整份 $g$ 的因子。再令 $I_{\overline{\mathcal T}}\otimes H^{2l-1}$ 由全局截面生成。取一组实基 $F_1,\ldots,F_s$，在
$$
  A=\operatorname{Tot}(H^{\oplus s})\xrightarrow{\pi} Z
$$
上以纤维坐标 $t_j$ 定义
$$
                R=R_0+\sum_j F_j t_j,\qquad W=\{R\ne0\}\subset A .
$$
$R$ 是 $\pi^*H^{2l}$ 的截面。记 $\mathcal L$ 为以 $\pi^*H^l$ 开根得到的反号局部系统。

计算 $R(\pi|_W)_! \mathcal L$。在 $\overline{\mathcal T}$ 外，每个纤维是 $\mathbf C^\times\times\mathbf A^{s-1}$，第一坐标带绕行负号，故全部紧支撑上同调为零。沿 $\overline{\mathcal T}$，开条件只剩 $R_0\ne0$，在
$$
               \mathcal T^\circ=\mathcal T\cap\{P_0\ne0\}\subset U_0
$$
之外纤维皆空。其上则是秩 $s$ 的整份向量丛，局部系统来自开 $P_0$ 的根，记为 $\mathcal L_0$。故对所有 $a$，
$$
           H_c^a(W,\mathcal L)
                       \simeq H_c^{a-2s}(\mathcal T^\circ,\mathcal L_0)(-s).
                                                                           \tag{1}
$$
可先对 $Z-\overline{\mathcal T}$ 的原像用紧支撑换底，得整个复形零，再由闭开局部化与向量丛 Thom 同构。这没有将 $P_0$ 的极点集额外留在或删出最后的未分歧底。

## 二　只有每份支撑的一次有贡献

对 $j\le N$，取 $a=2(n+s)-j$，右侧次数
$$
                     2n-j\ge 2n-N=2d-1.
$$
把 $\mathcal T^\circ$ 换成各 $\widetilde T_i^\circ=\widetilde T_i\cap\{P_i\ne0\}$ 的不交并，不改变这些次数的紧支撑群。确实在 $B$ 外已有同构；两边所删闭集的复维至多 $d-q$，其紧支撑群在 $2d-2$ 及以上都为零，因为 $q\ge2$。在两边的局部化列上比较即可。由 Poincaré 对偶及第 531 页 (1)，可得
$$
                H^j(W,\mathcal L)=0\ (j<N),\qquad
                    \dim H^N(W,\mathcal L)=2k.                           \tag{2}
$$
具体 $2n-j>2d$ 时由维数消失，等于 $2d$ 时各支撑用反号零次为零，等于 $2d-1$ 时每份给反号一次的对偶，维数恰二。

## 三　固定一枚不可约丰沛实分歧

令 $t_j$ 取一般的 $H$ 的实全局截面，所得 $R$ 在 $Z$ 上记作 $R_*$。由[第 530 页](./530-real-linear.zh.md)第二种情形，(2) 仍对 $U=Z-\mathcal D,\ \mathcal D=\{R_*=0\}$ 上的反号局部系统成立，因为 $N<n$。

$\mathcal D$ 可同时取约化不可约。在线性系中使用全部 $F_j t_j$，基集只在 $\overline{\mathcal T}$，其余维 $q\ge2$。系在此以外的任一 $F_j\ne0$ 片给出整张很丰沛嵌入，所以像维大于一，且无固定除子。加入 $R_0$ 后仍然如此。由 Bertini 不可约和光滑性定理，一般成员在基集外光滑且整体不可约。没有支撑在基集内的除子分量，故约化；也可用光滑底上 Cartier 除子无嵌入分量。将 $R_0$ 的系数归一至一即可。由于它在 $H^{2l}$ 中，$\mathcal D$ 丰沛。

以上一般选择可在 $t_j=0$ 的任意小实邻域完成。特别 $R_*/g^{2l}$ 可与 $P_0$ 在 $M$ 上任意一致近且严格正。它在 $\mathcal T$ 上恰等于 $P_0$，故沿 $\mathcal T\cap M$ 恒为一。取
$$
                    V=\{w^2=R_*\}\subset H^l|_U .
$$
它是实平展二盖，因沿 $\mathcal D$ 的赋值为一而连通，沿 $M$ 由 $w/g^l>0$ 取同一截面。$U$ 是整个 $\mathcal D$ 的补集，不再删任何点。尤其 $\mathcal T^\circ$ 此时为 $U$ 的闭子簇，因 $\overline{\mathcal T}$ 在原边界处已全落入 $\mathcal D$。式 (2) 正是 $V$ 的低次反号及中次维数的断言。这里没有主张分歧奇点集的维数也同时最小。
