# R04e：低指数 $3/2$ 右侧的无维比较窗口

**定理。** 存在绝对常数 $\eta>0$，使得对
$$
         \frac32\le p\le\frac32+\eta
$$
以及任意有限两块行、任意有限列数、相容复矩形块组成的矩阵 $T$，均有
$$
             \boxed{\ \|T\|_p\ge\|C_p(T)\|_p,\qquad
                       C_p(T)_{ij}=\|T_{ij}\|_p.\ }                 \tag{1}
$$
不限制行比、列斜率、支撑、秩和梯度符号。这里是**经典推导**，调用下述已列出的纸面引理和固定版本的外部比较，并非 Lean 核验、同行审定或首创性结论。不提供 $\eta$ 的数值。与 [U49](U49-upper-near-three.md) 的高指数 $3$ 左侧窗口合用，得到两个无维邻域，而不是 MI-01 全解；特别不能由此填满 $3/2<p<2$、$2<p<3$ 尚未覆盖的中间指数。

## 1. 正确的极值量词和两列入口

若没有这样的窗口（先不含端点），存在 $p_n\downarrow3/2$，每个 $p_n>3/2$，各有严格违例，列数和所有尺寸均可随 $n$ 变化。对每个 $n$，**只固定这两个块行的输出维数**，在任意有限列数和相容输入宽度中令
$$
          \frac{\|T\|_{p_n}^{p_n}}{\|C_{p_n}(T)\|_{p_n}^{p_n}}
$$
取非零表的全局最小。这一最小值小于一且可达。确切地，固定一张表的标量 Gram $S=\sum c_jc_j^\top$，把竖拼块列 $F_j$ 变为 $\sqrt{a_j}F_j$，$a_j\ge0$、$\sum a_j c_jc_j^\top=S$；凹函数 $\operatorname{tr}(\sum a_j F_jF_j^*)^{p_n/2}$ 可取顶点最小，故只需保留至多三条线性无关的标量列外积。各竖拼列以 $F_jF_j^*$ 的平方根替代不改整体 Gram 和各格范数；归一分母为一后所得有限维集合紧。详见 [L01](L01-positive-signed-span.md) §2 取正则参数零、[R04b](R04b-lower-short-row-reduction.md) §2。所取表仍对不限列数和列宽的变分最坏。我们**不假设**这一替换保持最初违例的行比或角度。

这里必须单独排除至多两列。令 $C=C_p(T)$，$V=J_p(C)$，即把奇异值换为 $p-1$ 次幂。对 $n$ 足够大，$q=p_n/(p_n-1)$ 在 U49 窗口内。

* 若 $V\ge0$ 逐项成立，将 $V_{ij}$ 乘原块的单位 Schatten $q$ 对偶形状，零原块任选单位形状，所得 $D$ 满足 $C_q(D)=V$。整体 Hölder 和 U49 给
$\|C\|_p^p=\operatorname{Re\,tr}D^*T\le\|V\|_q\|T\|_p=\|C\|_p^{p-1}\|T\|_p$。
* 若有负项且至多两列，则 $V$ 至多一列两槽均**严格正**。这时用外部 [Davis 团队，Opposite，固定提交 7ab4f7d8](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d8784064866316540d42d7ca482fd7b85b/results/audenaert-norm-compression/opposite.md) 开头定理。它处理 $1<p<2$ 下，任意有限列中至多一列真梯度双正的情形；允许复矩阵，矩形可逐块行、列补零至同阶方块。核查范围见 [D01](D01-davis-source-audit.md)，应用见 R04b §1。我们不把带符号的 $V$ 误作某个普通上界压缩表。

故所取最坏点恰三列，原标量列外积线性无关。上述两条比较还迫使梯度有两条双正列及一条一正一负列，因每个非零列 $c_j^\top V_j>0$。**以下三射线排除不再需要该符号筛选。** 单独拿掉外部 Opposite 时，下面仍排除独立三射线极值；但不能借这个理由省略前面的两列有符号入口。

## 2. 三射线：紧项及全部退化尺度

对该严格极值写 $S=CC^\top,\ Q=TT^*$。有 $S\succ0,\ S_{12}>0$：三条非负列外积独立即排除秩一和不交行支撑。取 $s=p/2$，$\|S\|_s=1$，$\gamma=\|Q\|_s<1$，
$$
 t=p/(2-p),\quad K=t-1,\quad
 W=(Q/\gamma)^{1/(t+1)},\qquad H=S^{1/(t+1)} .
$$
以短行投影 $\Pi$ 定义 $\mathcal C(A)=\operatorname{tr}\Pi A(I-\Pi)A^K$。由 [L05](L05-three-ray-lower-bound.md) (7)–(8)，
$$
      \Delta=\mathcal C(W)-\mathcal C(H)>0,\qquad
               \mathcal D_t(W)-\mathcal D_t(H)\le0 .             \tag{2}
$$
这一步允许 $Q$ 奇异：追加变分先限于总支撑，二次配方再得到对任意对偶试探的上界；非零槽取通常微分，零槽仅用单侧不等式，详见 L05 §§1–2。三射线的全正重配仅需每个有限极值各自有一小邻域以求导，不要求这邻域大小沿序列一致。

记 $r$ 为 $C$ 的次首奇异值比。由 [R04](R04-lower-interior.md) 和 [R04a](R04a-uniform-lower-orthogonal.md) 的推论，$r\to0$。即若某子列 $r$ 一致离零，则 $H^K$ 的最小特征值在该子列一致离零；R04 迫非对角元趋零，再由 R04a 的统一近正交比较矛盾，不需在增长的矩阵维度中提取极限。故沿原序列
$$
 b=\lambda_-(H)/\lambda_+(H)=r^{2-p}\to0,\quad
 \tau=b^{t/2}=r^{p/2},\quad \sigma^2=b^K,\qquad 3<t\le7/2
$$
（指数上限只需从某项起）。首左单位向量记 $h=(u,v)^\top$，交换两行使 $u\ge v>0$，令 $d^2=u^2v^2$。有 $v^2/2\le d^2\le v^2$。

令 $U=W^{t/2},\ T_0=H^{t/2}$，故 $\operatorname{tr}U^2=\operatorname{tr}T_0^2=1$。对每个充分大的 $n$，在某个块行酉规范与补零后，都有同一个 $Z\succeq0,\ \operatorname{tr}Z^2=1$，使 $E=U-T_0\otimes Z$ 同时满足
$$
         b\|[E,\Pi]\|_2^2\le C_0\Delta,\qquad
         d^2\|E\|_2^2\le C_0 b^K\Delta .                         \tag{3}
$$
这里“同一个”指该表的两条估计共用同一个形状和基，非跨维度使用同一矩阵；$C_0$ 可取绝对常数。分界如下：

* 若 $v\ge\tau$，用 [R04c](R04c-weighted-polar-anchor.md) 的阈值系数固定为一。其首谱归一转为此处迹一归一，亏量和距离平方同除 $1+\tau^2$，故 $\|E\|_2^2\le C b^K\Delta/v^2$。由 $\|[E,\Pi]\|_2\le2\|E\|_2$ 和 $b^{K+1}=\tau^2\le v^2$ 即得 (3)。其中 $v$ 与 $\sigma$ 相比偏大及 $v$ 介于 $\tau$ 与常数倍 $\sigma$ 的区间分别由 R04c §§2、3 处理；归一接口见 [R04d](R04d-small-angle-reduction.md)。
* 若 $v<\tau$，自动 $0<d^2\le b^t$，且最终 $b\le1/64$。用 [L15a](L15a-weak-cross-anchor.md) (2)，再用 $E$ 自伴给 $\|[E,\Pi]\|_2^2=2\|E_{12}\|_2^2$，得 (3)。这一段不能以总误差直接代替交叉误差。

两段交界无空隙，也不需要 $v/\tau$ 有极限。由 [L15](L15-degenerate-hermite.md) (2) 和 (3)，
$$
 \mathcal D_t(W)-\mathcal D_t(H)
       \ge [K-C(1+C_0)(t-3)]\Delta>0
$$
从某项起成立，因 $K\to2$、$t\to3$ 且每项 $\Delta>0$。这与 (2) 矛盾；没有除以未经控制的小交叉或假设违例幅度一致离零。

## 3. 结论与边界

因此存在正的开窗宽度，不依赖行列数或块尺寸。对每一张固定有限表，范数及压缩范数随 $p$ 连续，故右极限包含 $p=3/2$。把宽度再缩小一次就可写成文首闭区间；无须把严格的 $t>3$ 余差式代入 $t=3$。三射线在该端点也可直接用 R04b §2 的三次恒等式排除。

本稿不声称全低指数等号分类。高指数比较使用 U49，**未**将 U50 的非负梯度等号结论用于带符号情形。一条主张远大于本文范围的全指数比较不能由这些窗口的存在推出。

## 4. 证明接口的固定版本

下列为本次拼接的主要输入和关键上游接口 SHA-256；更上游引理、原文来源及算术证书沿各稿列明的依赖读取，不把摘要当作重新形式化。U49 的上界入口含 R03a、R03b、U48 等；R04a 的近正交入口沿用其注明的 L08 系列与 L13 等证明。外部 Opposite 的完整提交号为 `7ab4f7d8784064866316540d42d7ca482fd7b85b`。

```text
39d89eb2b4bdaa629fcc4b7a8a0fce386a2a3030a5dd0314e04eb59e43cecba2  D01-davis-source-audit.md
6aa89b711ac71114d60a54248ed6fb923d346aebc9c4d0ca1ce76d73ddddfe9a  G01-common-row-gram.md
f7ecdf836af40ae1da3bbe28c860bcdc2f7ebb6609d9a5b4c896cced48c419cf  L01-positive-signed-span.md
6307da53bd7bc0fd2b6ee4ee14da7e10da7c7a5d4bedc9df99d81ea14c0c8785  L05-three-ray-lower-bound.md
dcedb8072ec9ced9427d148835a18cb026f4dd90694b03e3709e5cd96821a9d0  L11-polar-coherence-window.md
720574835abfa2cd1821eb80145588cf636ef34d347ac004be88b532ec277f26  L12-polar-stability.md
e7693f9c4fa1f8e8c0a543f1f0b7be517d51b38022349e8e016a6d21a3247147  L12a-near-rank-one-contacts.md
a13e382bcc75cfab41b4ef28d2b65829591041982a7881541ca50bb351ef965f  R03-contact-modular-bridge.md
6dd3bf7573c8113550530c517e7a3470cd8fa55713db39061d87ccc382c533c3  R03a-uniform-mismatch.md
941d4dccd42d53611dc8166e8af9808e7705c41a1650451f42dc382528aa53e1  R03b-compact-scalar-interior.md
bab512426d8385bc5f7fa8453c1abfedfd2f6bb459f64041fce16ee52ae7c617  R04-lower-interior.md
a90f322c78ba2cc5982ebf877aceb3f1fa89d7247d73ab73fe2962b0974d5cff  R04a-uniform-lower-orthogonal.md
9a99f78fc8bdc9631525ef9a5f23fc31675f2a35df4fd398ce97932666857bd7  R04b-lower-short-row-reduction.md
adf0761be2dd2db9a7335de5c4e415cf7e14d6252cc4453a1b6871ffcc8d1b20  R04c-weighted-polar-anchor.md
cb7e276341f3d40a8130f99e31f15f43b81d1e270fbe55abd8f836a2814e0f50  R04d-small-angle-reduction.md
2913a1b0516041a0a32aa6dc499a5826c0fff30d265bd8deb1f5b773ee255d2f  L15-degenerate-hermite.md
b46a0b0553d20a46e1850e502664977861b4867813bd9d9eef13b6cdbb9c3d91  L15a-weak-cross-anchor.md
286cf932333f22e3b2b41a2f91b28223333d97e91d7348acf0bb023a1f9faa6e  U48-cubic-scaling.md
501da776de353a39dfcfdab8ea1028148e0d90f8b98b5f788a874fb65bd139ee  U49-upper-near-three.md
```
