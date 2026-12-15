# L18-final：$p=8/5$ 两块行范数压缩下界

**定理。** 任取正整数 $m,n,N,d_1,\ldots,d_N$，令
$$
 T=\begin{pmatrix} A_1&\cdots&A_N\\B_1&\cdots&B_N\end{pmatrix},
 \qquad A_j\in\mathbb C^{m\times d_j},\quad B_j\in\mathbb C^{n\times d_j},
 \qquad C_p(T)=
 \begin{pmatrix}\|A_1\|_p&\cdots&\|A_N\|_p\\
                 \|B_1\|_p&\cdots&\|B_N\|_p\end{pmatrix}.
$$
以 $\|T\|_p=(\operatorname{tr}|T|^p)^{1/p}$ 记 Schatten 范数。则
$$
                       \boxed{\ \|T\|_{8/5}\ge\|C_{8/5}(T)\|_{8/5}\ } .
$$
包含实块、零槽、任意秩与任意有限相容列宽。下面是完整证明链的入口，含一处外部比较和两份可重放的下界参数证书。它给单指数的经典证明，不是全部指数的解答或 Lean 形式化，也不主张优先权。

## 1. 取得同一环境中的最坏点

全零表显然成立。若有严格违例，固定其两个输出维数 $m,n$，**从此允许全部有限块列数与任意相容有限列宽**。取
$$
 p=8/5,\quad C=C_p(T),\quad Q=TT^*,\quad S=CC^\top,\quad
 \lambda=\min_{T\ne0}\frac{\operatorname{tr}Q^{4/5}}{\operatorname{tr}S^{4/5}}<1 .
$$
[L01 §2](L01-positive-signed-span.md) 的极值存在论证在正则参数零时同样适用：删零列，若 $c_jc_j^\top$ 线性相关（$c_j$ 为 $C$ 的列），使各块列同时乘各自的非负标量，保持 $S$ 不变，沿权重线段由迹幂凹性选不增端点消去一列。至多三个独立外积即足；每列只需宽 $m+n$ 的左 Gram 平方根重建，归一 $\operatorname{tr}S^{4/5}=1$ 后为紧问题。达到最小值的实现再次消列仍是同一最小值，故可取列外积独立。$S$ 秩一或 $S_{12}=0$ 均由正半定矩阵的反三角不等式排除，故 $S\succ0,S_{12}>0$，列数必为二或三。

## 2. 两列入口

令 $J=S^{-1/5}C$。若某一槽 $J_{ij}\le0$，则**至多一列两项同时严格正**，并非要求另一列逐项非正。按 [D01 固定版本及审计](D01-davis-source-audit.md) 使用 Davis 团队的 [Opposite 定理](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d8784064866316540d42d7ca482fd7b85b/results/audenaert-norm-compression/opposite.md)，矛盾。

否则 $J$ 逐项严格正。此时原槽也非零，因为 $S^{-1/5}$ 的非对角元严格负。由 [L03 §§1–2](L03-dual-transfer.md) 的带常数对偶，在**相同** $m,n$、全部有限列数和列宽的环境，$q=8/3$ 和 $D=Q^{-1/5}T$ 满足
$$
 C_q(D)=\lambda J,\qquad
 \max_{X\ne0}\frac{\|X\|_q}{\|C_q(X)\|_q}
      =\frac{\|D\|_q}{\|C_q(D)\|_q}=\lambda^{-1/p}>1 .
$$
负幂只在支撑上取值。等号左端的上界由同形测试的块 Hölder 和标量 Hölder 得到，右端取等由最坏点的 Euler 式给出；没有改变输出上限、把列宽预先固定，或将有负槽的梯度取绝对值。[U57](U57-paired-Schur-potentials.md) 的 $8/3$ 上界排除此支。这里甚至只需 $D$ 为严格上界违例，而不是借用子环境中的极值冒充另一环境的极值。

## 3. 三列与完整参数域

沿 [L18 §1](L18-paired-lower.md)，三条独立外积给出
$$
 W=(Q/\gamma)^{1/5},\qquad \gamma=\lambda^{5/4},\qquad H=S^{1/5},
 \qquad
 \mathcal W(W)<\mathcal W(H),\quad
 \mathcal W(R)=\|P R^2(I-P)\|_2^2 .
$$
其中 $P$ 为一行投影。严格号来自 [L05](L05-three-ray-lower-bound.md) 的带符号接触 (7) 和三射线伸缩 (8)。L05 只在总支撑上取逆，零槽使用单侧变分；行伸缩作用在固定秩轨道，奇异 $Q$ 不用直接在零谱微分。三列这里没有梯度符号限制。L18 §§2–3 用反向有限伸缩及 [L17a](L17a-dual-moment-large-spectrum.md) (1) 的互补行压缩给出相反不等式的两种充分条件：两行正 $q_f$ 的 Schur 配对或任一行 $q_f=0$ 的单行证书。

按 L18 同除以最大标量谱值，$H$ 谱为 $1,t$，$0<t<1$。交换行后短侧在 $1$ 的谱权为 $0<w\le1/2$，长侧为 $1-w$。取 $uv=t^2+w(1-w)(1-t^2)^2$。依 [L18a §§1–5](L18a-lower-charts.md) 和 [R09](R09-long-row-virtual-shift.md) 逐域选择：

1. $5/8\le t<1$，两行 S0；$.4\le t<5/8$，短侧 S0，长侧 B2–B5（以 $.45,.5$ 和 $w=.25$ 为分界）。
2. $0<t<.4,\ w\le(6/5)t^{5/2}$，用 S0 和 B0、B1（$t=.25$ 分界）。
3. $.17\le t<.4,\ w>(6/5)t^{5/2}$，按 $w=.28,.39$ 分界，依次用 S0/M0、S1/M1、S2/M2。交界用同一对图，不混用移位。
4. $0<t<.17,\ w>(6/5)t^{5/2}$，R09 的长侧移位 $8uv/5$ 配 S0，或直接由 R09 的零差商变分免配对。虚移位只用于构造证书，绝不当作真实配对参数。

各分界点均在至少一组证书内。故必有 $\mathcal W(W)\ge\mathcal W(H)$，矛盾，证明完毕。

## 4. 验收范围

在本目录用启用断言的 Python 3.10+（SymPy、NumPy）运行：

```
python3 -BI check_l18a.py
python3 -BI check_r09.py
```

第一份验 12 张纯 F 图；第二份以更正后的 $\ell^3Z$ 系数 $B'=t^3,\ C'=(1-\ell^3)(\ell^3-t^3)$，验 F 图 29 叶、Z 图 263 叶。旧的 197 叶诊断不作为证据。以上只验下界参数多项式，非整篇数学证明的形式化；上界独立用 U57 所列脚本，外部来源及其适用范围见 D01。
