# 575　换内积的秩也计入时，一组有限测量的均值下界

接[第 571 页](./571-exact-polar.zh.md)。现在既问多少枚内积，又问信号的量级。下面用有限维随机矩阵的初等证明。高斯秩一测量及低秩恢复的相关背景见 [Kueng–Rauhut–Terstiege](https://arxiv.org/abs/1410.6913)、[Kabanava 等](https://arxiv.org/abs/1507.07184)。这里只需无算法的存在性，且允许每个矩阵使用任一给定数目的方向。

**引理。** 固定正整数 $b$。对所有充分大的 $s$、所有 $1\le h\le s$，存在至多 $C_b s$ 枚 $s\times s$ Hermitian 矩阵 $H_j$，使
$$
       \|H_j\|_{\rm op}\le1,\qquad\operatorname{rank}H_j\le h ,
$$
且对任一秩至多 $b$ 的**复矩阵** $Z$，
$$
     c_b\frac{\sqrt h}{s}\|Z\|_F
           \le\frac1m\sum_{j=1}^{m}|\operatorname{tr}(H_j Z)|
           \le C_b\frac{\sqrt h}{s}\|Z\|_F.                            \tag{1}
$$
$\|\ \|_F$ 表 Frobenius 范数。常数与 $h$ 无关。

## 一　固定一枚 Hermitian 测试

先取 Hermitian 的 $Z$，秩至多 $2b$ 且 $\|Z\|_F=1$。每份取 $h$ 枚互相独立的标准复高斯向量 $g_a$ 和独立等概率符号 $\tau_a$。令
$$
                   R=\frac1{\sqrt h}\sum_{a=1}^h \tau_a g_a g_a^\dagger ,
                         \qquad T=\operatorname{tr}(R Z).
$$
记单枚 $U_a=\tau_a g_a^\dagger Zg_a$。它均值零，二阶矩是 $1+(\operatorname{tr} Z)^2$。确实对角化后 $|g_i|^2$ 是均值、方差都为一的独立指数变量。$|U_a|$ 至多 $2b$ 个这种指数变量之和。因此有仅依赖 $b$ 的固定指数矩界，且对充分小的 $|t|$，
$$
                     \mathbf E e^{tU_a}\le 1+C_b t^2 .
$$
用均值零与 $\mathbf E(U_a^2 e^{|tU_a|})$ 的统一界即可。独立相乘给 $\mathbf E e^{tT}\le e^{C_b t^2}$，于是 $\mathbf E e^{c_b |T|}$ 与 $\mathbf E T^4$ 都一致有界。而 $\mathbf E T^2\ge1$，故 $\Pr(|T|\ge1/2)\ge c_b>0$，例如在该事件上用 Cauchy–Schwarz。

独立取 $m$ 份 $R_j$。对固定 $Z$，$\frac1m\sum|\operatorname{tr}(R_jZ)|$ 不在某个固定正区间 $[c,C]$ 的概率至多 $2e^{-c'm}$。上端用上面的指数矩及 Markov，下端对 $|T|\ge1/2$ 的指示量应用同一指数估计，$c,C,c'$ 只随 $b$ 变。

## 二　整张单位表

在秩至多 $2b$ 的单位 Hermitian 矩阵中取 Frobenius 距离 $\delta$ 的网，点数至多 $\exp(C_{b,\delta}s)$。可分别在 $s\times2b$ 等距标架及实特征值单位球面取固定细度网，用体积比界及谱分解即得。固定小 $\delta$，再取 $m$ 为 $s$ 的足够大常数倍，则以趋一概率同时在网点得到 $[c,C]$。

记上述均值在全体秩至多 $2b$ 的单位 Hermitian 矩阵之上确界为 $M$。任一枚单位测试与最近网点之差秩至多 $4b$，按谱分为两枚秩至多 $2b$ 的正交部分，范数和至多 $\sqrt2\delta$。故 $M\le C+\sqrt2\delta M$，下界至少 $c-\sqrt2\delta M$。取 $\delta$ 足够小即得整表双侧界。对复矩阵写 $Z=A+\mathrm i B$，两份 Hermitian 部分秩各至多 $2b$，范数平方和是 $\|Z\|_F^2$。测量实、虚部分别为前两项的测量，给复矩阵同阶双侧界。

## 三　同时保证算子范数

$R_j$ 的算子范数至多 $\|G_j\|_{\rm op}^2/\sqrt h$，其中 $G_j$ 以这些 $g_a$ 为列。对单位 $x$，$\|G_j^\dagger x\|^2$ 是 $h\le s$ 个指数变量之和，故取足够大 $C$，超过 $Cs$ 的概率至多 $2^s e^{-Cs/2}$。取 $\mathbf C^s$ 单位球面的 $1/2$ 网，至多 $5^{2s}$ 份，全部通过时 $\|G_j\|_{\rm op}^2\le4Cs$。故可使整批 $m$ 份都通过，又同时有第二节结论。取 $H_j=\sqrt h\,R_j/(4Cs)$ 完成证明。为取得 (1)，并未令每个 $H_j$ 满秩或要求这些矩阵形成某个特定群。
