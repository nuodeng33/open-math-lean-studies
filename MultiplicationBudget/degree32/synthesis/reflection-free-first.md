# 完整四次窗口中，第一个奇方向不可能出现

**定理。** 在[完整四次窗口](reflection-free-wide.md)的最后两个方向中，\(\bar\lambda\ne0\) 的方向不可能有反射固定且在剩余域上作用恒等的位。这里 \(\lambda=(B-2l)/\omega\)，不能把 \(s,r\) 预先当作 \(\alpha F/2,\alpha G/2\)。

## 1. 第六行和混合第三行的常数

沿用上文的 (1) 至 (3)，取 \(\omega=l/3\)。于是 \(\lambda\to-8,\ B/\omega\to-2,\ K,H,F,j,P'\to0\)。已知
\[
 Z=\frac r{\omega t}\to z=-8/3,\quad
          s,\ c/t\text{ 整},\qquad \alpha\text{ 有极点}.
\]
写
\[
 e=1/\alpha,\quad \mu=1/t,\quad v=\omega^2,\quad
 L=L_2-kL_4,\qquad U_0=P_6-2kP_8 .
\]
下标 \(L_i\) 指原 \(T=WV+L(X)\) 的余式槽，\(L\) 单独出现时表示上述标量。由高奇行解得
\[
 D\to Ck-k^3,\qquad N\to -2\bar L.
\]
如无混淆，下文的箭头右边对整量均取剩余。\(L,U_0\) 都是单位。因为偶截面最初 19 量，\(A=2k,F=0,D=Ck-k^3\) 已使其降至 16，\(L=0\) 或 \(U_0=0\) 在剩余中各是额外独立关系，不能给出一般的 16 个偶标签。特别 \(L_4=-E-kD-MC\)，而 \(L_2,P_6\) 仍自由。

将十一、九行除以相应的 \(t\) 或 \(t^2\)，再将低六、三组合除以 \(t^2\)，得到
\[
 \bar s=L/z,\quad \overline{c/t}=g/(2z),\qquad
 tK\to3s+L=-L/8,\qquad tH\to 4zs+2zL=-4L/3.
\]
这里两个乘积的整性也由这两行直接得出。第三组合中 \(-4rst\) 在此尺度仍有贡献。因 \(H=eP'\)，\(P'\to0\)，有 \(\mu=o(e)\)。从 \(24H-15K\lambda=(8Y_{27}-7Y_{30}Y_{29})/\omega\) 得 \(\tau/\omega=O(\mu)\)。

## 2. 比较三种尺度

由十和七组合
\[
 F=v Z^2+O(\mu),\qquad
 j-P'=(\lambda-2Z)F+O(\mu),\quad
 j=eN,\quad P'=(tH)\mu/e.                                   \tag{1}
\]
令 \(W_c=\mathcal B e^3\)。将商侧 (1) 乘 \(e^3\)，记其第六和第三组合右边一次、二次于 \(\alpha\) 的系数为 \(A_i,B_i\)。即
\[
\begin{aligned}
 W_cF&=-K+eB_6+e^2(s+A_6)+O(e^3),\\
 W_cg&=Ze^2 t-\lambda+O(e),\\
 W_c(j-P')&=H-2K\lambda+e B_3+
                    e^2(KZt+\lambda s+A_3)+O(e^3).
\end{aligned}                                                  \tag{2}
\]
[系数程序](reflection_free_first.py)中 cols 展开
\[
 \alpha(hX^3V-UL)+\alpha^2 U G_4-\alpha^3 U^2+
       (V-\alpha U)\alpha(FX^2+GX)
\]
的投影。此式中 \(L,U\) 是多项式，最后一项来自保留两条自由列。得到
\[
 A_6\to-L,\quad A_3\to8L,\qquad
 B_6=(-10F+80v-2j-P')/6+O(\mu),\qquad B_3=-8B_6+O(\mu).
\]
准确取这些误差时，可将 \(A,B/\omega,\chi/\omega\) 换为 \(2k,-2,-2k\)。误差为 \(O(\mu)\)，因为 \(K,H,\tau/\omega=O(\mu)\)。再由 \(Y_{25}/\omega,Y_{23}/\omega\) 以常数主元解 \(V_1/\omega,D\)。特别
\[
             D=Ck-k^3-2F/3-5v/3-j/3-P'/6+O(\mu).
\]
这里没有先舍弃三个奇量相乘的项。

由 (1) 及 \(tH\) 是单位，\(\mu=O(e^2,ev)\)。若 \(|v|>|e|\)，则 \(|F|=|v|,\ |\mu|=|ev|\)。第六行得 \(W_c=O(e)\)，第五行右侧趋于 8，矛盾。故 \(v=O(e),\ \mu=O(e^2)\)。现在
\[
 W_cF=O(e^2),\qquad
 W_c(j-P'+8F) = H+8K+ e^2 KZt+o(e^2).                        \tag{3}
\]
这里用 \(\lambda+8=O(\mu)\)。令 \(T_c=te^2\)。

### 若 \(v/e\) 为单位

此时 \(W_c=O(e)\)，第五行给 \(T_c\to3\)。式 (1) 依次给
\[
 P'/e\to-4L/9,\quad j/e\to-2L,\quad F/e\to7L/12,\quad
                     v/e\to21L/256 .
\]
第六行除以 \(e^2\) 给 \(W_cF/e^2\to-407L/864\)。但 (3) 右边除以 \(e^2\) 后趋于 \(-4L/9\)，左边的剩余必须是 \((z+8)(-407L/864)\)。二者不同。

### 若 \(v/e\to0\)

由 (1) 得 \(P'/e\to-2L,\ T_c\to2/3\)。第五行给 \(W_cg\to56/9\)，所以 \(F=O(e^2)\)，继而 \(v=O(e^2)\)。实际上 \(v=o(e^2)\)。位上的反射固定剩余域，若一致化元在反射下的首项乘子为 \(a\)，则 \(a^2=1\)。由 \(\tau\mapsto-\tau\) 得 \(a=-1\)。因此奇量 \(\omega\) 阶奇，偶量 \(e\) 阶偶，\(\omega^2\) 与 \(e^2\) 不可能同阶。

现在第十行除以 \(t\) 给
\[
                   tF\to 9gL/64-U_0 .
\]
若 \(W_c\) 有极点，则 \(W_cg,W_ctF\) 整迫 \(g,tF\to0\)，违背 \(U_0\) 为单位。故 \(W_c\) 整。计算第七行的下一阶时，先从 \(Y_{21},Y_{17},Y_{15}\) 以主元 \(2,1,1\) 依次解 \(L_1/\omega,P_5/\omega,P_3/\omega\)，并以 \(Y_{19}\) 检查 \(P_7/\omega=2L\)。程序 last_seventh 验证，在 \(K=0\) 的代入上，代入 \(r=\omega tz,c=tg/(2z)\) 后第七组合除以 \(\omega\) 的 \(t\) 系数为 \(11gL/24-4U_0/3\)。恢复二次项另有 \(tK g\to-gL/8\)。因此
\[
        t(j-P')-z tF\to gL/3-4U_0/3 .                        \tag{4}
\]
这里 \((\lambda-2Z)tF\) 可用 \(z tF\) 代替，是因为 \(tF\) 已整。

设 \(A_*=\overline{W_ctF},B_*=\overline{W_cgL},C_*=\overline{W_cU_0}\)。第六行、第五行、第十行和 (3)(4) 给
\[
 A_*=-L/8,\quad B_*=56L/9,\quad A_*=9B_*/64-C_*,\quad
       16A_*/3+B_*/3-4C_*/3=-19L/9 .
\]
前三式使末式左边等于 \(2L/27\)，矛盾。

两种情形已尽。[Lean](ReflectionFreeFirst.lean)证明两组极限方程均强迫 \(L=0\)，以及首个常数恢复。其余系数核验为精确多项式运算，阶比较是书面证明。
