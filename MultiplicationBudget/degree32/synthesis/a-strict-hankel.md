# 严格主导的两个 Hankel 极点

在[大四次位移页](a-strict-quartic.md)末尾的余区，若
\[
       |K|<|R_{15}^{\rm phys}|,\qquad |\ell|<|R_{15}^{\rm phys}|,
\]
恰有一个一次主导的十一阶极点和一个二次主导的十三阶极点。此处仍只要求穷尽可实提升的位。下标 0 为原量。令
\[
 m_i=\operatorname{res}(X^i\bar R/\bar S)/\tau,\quad
 m_0=1,\quad y=m_1,\quad C=m_2-y^2,\quad D=m_3-y m_2,
\]
其中横线指原多项式，\(\tau=\bar R_{15}\)。再置
\[
 b_*=-D/C,\quad P=m_4-m_2^2+b_*D,\quad
 Q=m_5-m_2m_3+b_*(m_4-y m_3)-yP .
\]
它们都是非零一般标签。用[有限 Hankel 页](a-critical-hankel.md)的两个矩阵 \(M_C,M_D\)，有 \(\det M_C=\tau^3 C P,\ \det M_D=\tau^3 C Q\)。本页不以 \(C\) 表示电路类别。

## 1. 只用前六行压低尺度

取 \(\alpha=\rho^{17}\tau\)，有 \(\epsilon=K/\alpha\to0\)。[两条实上界](a-strict-axes.md)给 \(u/\alpha,w/\alpha\) 有限，至少一项趋零。\(g/\alpha^2\) 发散时两轴都趋零，而第 3 行的线性系数趋向 \(-1\)，矛盾。

若有单位轴，以该轴为振幅，记 \(r\) 为物理 \(R_{15}\) 除新振幅，仍为单位。若归一四次位移的平方比新 \(\epsilon\) 大，用[小 K 铅笔 §1.2](a-zero-pencil.md)的两行表，矛盾。反之，[小 K 旧页 §3.2](a-shift-zero.md)前六行给 \(u\) 是单位轴，\(3b=S_{13}+r\) 于剩余，故只可能 \(b=1,\ r\to3\)，归一化的 \(w,\ell,g\) 都是 \(O(\epsilon)\)。这两处高振幅项含 \(\delta=\alpha_{\rm new}\epsilon^3\)，在用到的首式中都没有贡献。

把 \(w,\ell,g\) 的归一量再除新 \(\epsilon\)，依次记 \(W,\lambda,G\)。第 0 至 5 行各再除 \(\epsilon^{1,1,1,1,2,2}\)。在 \(\rho=0\) 且 \(a=0\) 时，任意小 \(\epsilon\) 都有精确解
\[
      W=\lambda=G=0,\qquad r=3+4\epsilon+\epsilon^2 .
\]
按 0、1、2、5、3 行解 \(W,G,r,\lambda,a\)，原点主元 180。因此所余第 4 行必被 \(\rho\) 整除，商在原点对归一化的第 14 槽的系数为 \(5/4\)，无此分支。[程序](a_strict_hankel.py)在这里把第 34 槽保留为 \(r\)，其它余式槽按物理权输入，再除 \(u\) 时出现的因子 \(r/\tau\) 在该一次系数中应取 \(3/\tau\)。因而若以原始 \(\bar R_{14}\) 表示，商是 \(15y/4\)。

若两轴都小，用[小 K 铅笔 §1.1](a-zero-pencil.md)的两组权，和[同尺度页 §1](a-joint-ends.md)相同，第 5 行代替末行即可。故
\[
      (U,W,\lambda,G)=(u/K,w/K,\ell/K,g/K^2)
\]
全都有限。下文回到 \(\alpha=\rho^{17}\tau\)。

## 2. 两条余式

各行按振幅除幂后再除 \(\epsilon^{1,2,2,2,3,3,2}\)。先按 0、2、3、5 行解 \(\lambda,U,G,W\)。两图的剩余解分别为 \((0,0,0,0),(0,0,1,0)\)，行列式都为 \(-1/2\)。记所余第 1、4 行为 \(F,H\)，末行的常数首项为 \(1/4\)，恢复目标后增加 \(2\epsilon^2 U\rho^{12} R_3/\tau\)。在 \(\epsilon=0\) 时用有限 Hankel 页公式，置
\[
 B_i=\lambda\rho^i m_i+b\rho^{i+1}m_{i+1}+a\rho^{i+2}m_{i+2}+\rho^{i+4}m_{i+4}.
\]
有 \(B_0=0,\ F=B_1,\ U=B_2,\ W=2\rho y U,\ 2H=B_3-\rho yU+(\rho^2\bar S_{14}-a)F\)。这些恒等式也从程序中的幂次归一直接得到。

一次主导 \(b=1\)。余式为
\[
 \begin{aligned}
 F&=5\epsilon a+\rho^2 C+o(\epsilon a,\rho^2),\\
 H&=-3\epsilon\rho y-10\epsilon a^2-Ca\rho^2/2
        +o(\epsilon\rho,\epsilon a^2,a\rho^2)+O(\rho^4).
 \end{aligned}
\]
为验证任意相对阶，先用上面的 \(\epsilon=0\) 式。含 \(\epsilon\) 的部分按 \(\rho,a\) 模三权 \(1,2\) 计，\(F,H\) 的权分别为 \(2,1\)，因为 \(\epsilon\) 权零，主元唯一。故分别属于 \(\epsilon(a,\rho^2)\) 与 \(\epsilon(\rho,a^2)\)。脚本按权 \((\epsilon,a,\rho)=(3,1,2)\) 递推到五阶给所列系数。

第一式迫 \(\epsilon a\sim-C\rho^2/5\)。第二式剩下 \(\epsilon(-3\rho y-15a^2/2)\) 两项必须同阶，因为 \(\rho^4=o(\epsilon\rho)\)。取 \(s=a,\ \rho=s^2 z,\ \epsilon=s^3 E\)。两行除 \(s^4,s^5\) 后得
\[
  5E+Cz^2=0,\qquad -10E-3Ezy-Cz^2/2=0 .
\]
故 \(z=-5/(2y),\ E=-5C/(4y^2)\) 于剩余。\(U/s^3\to E,\ W/s^5\to2Ey\)。

二次主导 \(a=1\)。此时
\[
 \begin{aligned}
 F&=\epsilon+\rho^2 b C+\rho^3D+o(\epsilon,\rho^2 b,\rho^3),\\
 2H+F&=-\epsilon+O(\rho^4 b,\rho^5)+o(\epsilon).
 \end{aligned}
\]
第二式迫 \(\epsilon=o(\max(|\rho^2 b|,|\rho^3|))\)，故 \(b\sim\rho b_*\)。置 \(s=\rho,\ b=s z,\ \epsilon=s^5 E\)。两行除 \(s^3,s^5\) 后首式为
\[
 Cz+D,\qquad -E+Q(z)+\bar S_{14}(Cz+D)
\]
其中 \(Q(z)\) 指上式将 \(b_*\) 替换为 \(z\)。于是 \(z=b_*, E=Q\) 于剩余，且 \(U/s^4\to P,\ W/s^5\to2yP\)。

## 3. 局部参数与实符号

取 \(t=s^3\) 或 \(s^2\)。一次图 \(t=a_0^3/b_0^2\)，二次图 \(t=1/a_0\)。一次图 \(s\mapsto\zeta s\) 时 \(\rho\mapsto\zeta^2\rho\)，二次图 \(s\mapsto-s\) 时 \(b\mapsto-b\)。物理权与主元唯一性保证所有原量下降到 \(t\)。故 \(t\) 真是局部参数。末行给
\[
\begin{array}{c|cc}
 & K_0\text{ 首项} & t^nR_3\text{ 极限}\\\hline
 n=11&z^9 E\tau t^7&-\tau/(8E^3z^{12})\\
 n=13&Q\tau t^7&-\tau/(8P Q^2).
\end{array}
\]
两处 \(K_0u_0w_0\) 在穿孔域非零，且如前页，独立的冻结目标和发散的 \(R_3\) 保证其它通用守卫。每处都恰有一端可实提升。

按列 \((\lambda,U,G,W,E,z,s)\) 求[原定向](a-orientation.md)。行顺序 0、2、3、5、1、4、6 为偶置换。二次图用 \(H+F/2\) 替换 \(H\)。两条余式的主元各为 \(75C/(4y), C/2\)。源换元行列式乘全体行乘数与原分母各为
\[
             3E^3 U s^{77} z^{36}/\tau^7,\qquad
             2E^3 U s^{49}/\tau^7 .
\]
分子首项为 \((-1/2)\) 乘两条余式主元，再乘 \(-33/(4s)\) 或 \(-26/(4s)\)。代入 \(K_0>0\) 的一侧，结果如下。

| 图 | \(\operatorname{sgn}R_3\) | 对 \(I_A\) 的贡献 |
|---|---|---|
|一次| \(\operatorname{sgn}y\) | \(+1\) |
|二次| \(-\operatorname{sgn}(PQ)\) | \(\operatorname{sgn}(C P)=e_0\) |

二次图比值的首项为 \(13C\tau^7/(16P Q^3s^{54})\)。这里 \(s^{54}=t^{27}\)，在 \(t<0\) 时为负。用 \(Q\tau t>0\) 得符号为 \(\operatorname{sgn}(CP)\)，见[符号核验](AIndexAssembly.lean)。

[Lean](AStrictHankel.lean)核验两个行列式化简与一次图的恢复方程。上述穷尽、级数和定向为计算机辅助经典证明。有序复次数下界为 \(23768+2(11+13)=23816\)。

## 4. 只余一个振幅区

现在只须处理物理 \(K\to0,\ |K|\ge|R_{15}^{\rm phys}|\)，且 \(u,w,\ell=O(K)\)，\(g\) 任意。把该区域扣除旧的 56 与 148 两批之后的两端贡献记 \(D_+,D_-\)。以前页的 \(C_\pm\) 替换得
\[
\begin{aligned}
 2 I_A&=24+\operatorname{sgn}(A\tau)-L_{51}-n+
   2\chi+J_5+J_6+2G_0+D_++D_-,\\
 D_+-D_-&=(2-n)\operatorname{sgn}j
          -2G_1-\operatorname{sgn}\tau.
\end{aligned}
\]
这里用 \(\operatorname{sgn}(\tau\det M_D)=\operatorname{sgn}(CQ)\)。
