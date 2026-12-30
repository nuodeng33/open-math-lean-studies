# 方格秩二丛的光滑标架、陈联络与实际四次积分

主入口 `KSFullPullWitness.lean` 的 `KSPull.surfaceWitness` 同时给出秩二输入的简单性、所有有限指数子格上的整列斜率检验、酉格相容、截断反全纯算子平方、四次积分和这个度量的非本原性。`KSFullPullRows.lean` 中 `KSPull.rowTheorem` 把积分公式及算子平方推广到任意整数行。

## 1. 两种正则性下不同的分裂结论

KSTheta 的扩张不能全纯分裂。本包先在光滑范畴给出具体分裂。为使格平移公式保持原状，仍用 $\theta,\Phi_n,S_n$ 表示该包中的 Jacobi 函数、乘子和有向有限和。取 $r\in\mathbb Z$ 使 $-1/3<\operatorname{Im}z+r<4/3$，置
$$
 \alpha=\operatorname{smoothTransition}(3(\operatorname{Im}z+r)-1),\qquad
 f(z)=-(1-\alpha)S_r(z)-\alpha S_{r-1}(z).
$$
重叠处两个值恰相同，故得光滑函数。实平移不改变它，虚平移满足
$$
 \Phi_n(z)f(z+n\mathrm i)=f(z)+S_n(z).
$$
取上三角矩阵
$$
 S(u,v)=
 \begin{pmatrix}1&\theta(u)f(v)\\0&1\end{pmatrix}.
$$
则 $T_a S(z)=S(z+a)\operatorname{diag}(1,N_a(z))$，其中 $N_a=\Phi_n(v)/\Phi_m(u)$。

继续对非酉乘子归一化。写
$$
 H(u,v)=e^{\pi((\operatorname{Im}v)^2-(\operatorname{Im}u)^2)},\quad
 \rho_a(u,v)=e^{-2\pi\mathrm i(n\operatorname{Re}v-m\operatorname{Re}u)}.
$$
有 $N_a(z)H(z)=H(z+a)\rho_a(z)$。对 $U$ 构造的标架为 $S\operatorname{diag}(1,H)$，酉乘子是 $\operatorname{diag}(1,\rho)$。对 $V$ 取 $S(2Lz)\operatorname{diag}(H(Lz)^{-2},H(Lz)^2)$，酉乘子是 $\operatorname{diag}(\rho^{-2},\rho^2)$，此处的 $\rho$ 使用 $L$ 变换后的格和坐标。以上仅涉及光滑的范畴改变，不与前一份的全纯非分裂或简单性冲突。

## 2. 两份联络

在酉标架中先给出便于求值的对角联络。对幂次 $q$ 的一维块，势为
$$
 A_{0,q}=2\pi\mathrm i q\left(
   \operatorname{Im}v\,d\operatorname{Re}v-
   \operatorname{Im}u\,d\operatorname{Re}u\right).
$$
其格变换用真实 Fréchet 导数核验。除以 $-2\pi\mathrm i$ 后，曲率在格对上的值就是 KSSigma 由乘子对数算出的交替整数表乘以 $q$。

只用对角联络无法保证得到给定的全纯结构。对上面的标架矩阵 $g$，另定义
$$
 P_w=g^{-1}(d_wg+\mathrm i d_{\mathrm i w}g),\qquad
 A_w=(P_w-P_w^\dagger)/2.
$$
由 $P_{\mathrm iw}=-\mathrm i P_w$ 有 $A_w+\mathrm iA_{\mathrm iw}=P_w$。这样得到反 Hermite 的陈联络。给定 $T_ag(z)=g(z+a)D_a(z)$，对等式作两倍反全纯微分，因 $T_a$ 全纯得到 $P$ 的变换式。减去 $A_0$ 的相应式子后，差只按酉共轭变化。故取反 Hermite 部分再加回 $A_0$ 即给出 $A$ 的完整格变换律。

## 3. 拉到九向构造的实际三十二个实坐标

设 $M$ 是从 $\mathbb R^{32}$ 到 $\mathbb C^2$ 的任意实线性映射，带有相容整格同态。把上面的酉过渡、$A_0$ 和 $A$ 都沿同一个 $M$ 拉回。两份都直接成为 KSChern 的下降联络。用该包的 Chern–Simons 公式及周期三式积分为零的结论，得到两份联络对任意四个整数方向的四次积分相同。对角联络的值可直接读出。设 $D$ 是上述乘子表，$p,q$ 是两对角幂次，$s_1,\ldots,s_4$ 是所测整数方向的格像，则结果为
$$
 (p^2+q^2)\left(D_{12}D_{34}-D_{13}D_{24}+D_{14}D_{23}\right),
 \qquad D_{ij}=D(s_i,s_j).
$$
所积的是除过 $(2\pi)^2$ 的半迹四式在这四个方向上的值，测度是三十二维实环面的归一 Haar 测度。取 $M$ 为首个四实坐标块，周向按实、虚、实、虚排列，$U$ 的积分为 $-1$，$V$ 再除以秩得到 $-8$。

若 $M$ 还和九向构造中心的复结构相容，则 $g$ 给出的光滑算子共轭使 $A$ 的两倍反全纯方向微分等价于覆盖上的普通反全纯微分。KSChern 的截断算子平方公式从而给出 $(0,2)$ 读数逐点为零。此处覆盖上的共轭仅服务于局部曲率检验，不能推出商环面上全纯平凡。八组四元坐标的任意整数行都经核对满足所需相容性。

## 4. 尚需处理的部分

对 $V_j$，这里的具体光滑度量无法用作所需的反自对偶度量。原点附近拼接函数恒为零，故陈联络在那里与对角联络相同。`KSSmooth.primitiveFails` 在原点检出
$$
 F(X,\mathrm iX)+F(Y,\mathrm iY)\ne0.
$$
这给出当前度量的具体失配。通过其他度量达到 Hermite–Einstein 方程、反自对偶性和整张超凯勒球面的超全纯性仍需证明。此处的 $-8$ 是第 611 份中单个输入的归一化数值，不能替代后面的外张量积、导出推前和形变论证。

## 复核

在本目录运行

```text
python verify.py --packages <Mathlib 的 .lake/packages 目录>
```

用 Lean 4.37.1 和固定 Mathlib 重编 220 个本地模块，参数为 `-j1 --trust=0 -DwarningAsError=true`。依赖同级目录 `Nine`、`KSFull`、`KSSpectral`、`KSMotion`、`KSEnergy`、`KSTorus`、`KSChern`、`KSTheta` 及 `KSSigma`。对本包 160 个定理及 13 个定义做公理审计，检查 164 条实际证明路径和入口导入闭包，最后执行 `leanchecker --fresh KSFullPullAudit`。
