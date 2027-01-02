# 全纯陈形式 I　平凡丛上的一个可任意放大的初始度量

手证，以下始终用全纯结构的 Chern 联络。目标是让全部指定的
\(dd^c\) 恰当 \((a,a)\) 型同时为一张全纯平凡丛的正次陈特征形式。
[Pingali–Takhtajan，定理 3](https://arxiv.org/pdf/1102.1105)
曾给出用两份度量之差的表示。这里针对光滑射影底，要求单份度量的陈形式，
并控制总秩。构造受 [jets 660–663](../JetCriteria/660-clifford-words.zh.md)
中逐点满射和大参数的启发。此处不加非全纯的联络项。
全文取
\[
  \operatorname{ch}_a(h)=\frac{(i/2\pi)^a}{a!}\operatorname{Tr}F_h^a,\qquad
  D=dd^c=i\partial\bar\partial .
\]

## 一　射影空间上的标架

在 \(\mathbf P^n\) 上取标准正合列
\[
 0\longrightarrow L=\mathcal O(-1)\longrightarrow V=\mathcal O^{n+1}
   \longrightarrow Q\longrightarrow0.
\]
令
\(E=\bigoplus_{j=0}^{n-1}\Lambda^j V\)，秩 \(r_n=2^{n+1}-n-2\)。
对标准常度量作正交光滑分裂，在其中写
\[
  E=A\oplus B,\qquad
  A=\bigoplus_{1\le j\le n-1} L\otimes\Lambda^{j-1}Q,\qquad
  B=\bigoplus_{0\le j\le n-1}\Lambda^j Q .
\]

\(A\) 是全纯子丛，\(B\) 作为全纯商，而非假设这份分裂全纯。
可沿任一全纯映射拉回到别的底。
用 \(h_A,h_B\) 表示初始度量，取 \(K>0\) 及 \(B\) 上的自伴随场 \(\tau\)，
令
\[
 h(K,\tau)=K h_A\oplus h_B e^\tau .
\]
当 \(\tau=0\) 时，所有正次陈特征形式恒为零。
确实在 \(\mathbf P^n\) 上它们是酉不变的恰当形式，原函数取酉平均后为
不变奇次形式，因每点稳定子中有使切空间反号的元而为零。
随后拉回仍为零。也可由以下分块直接看出。

## 二　大参数只有有限次

把 \(\bar\partial_E\) 的右上块记作 \(\beta\in\Omega^{0,1}\operatorname{Hom}(B,A)\)，
令 \(\beta_\tau^*\) 为按 \(h_A,h_Be^\tau\) 和共轭形式取的左下伴随。
由度量相容及固定 \((0,1)\) 部分，联络和曲率为
\[
 \nabla_{K,\tau}=
 \begin{pmatrix}\nabla_A&\beta\\-K\beta_\tau^*&\nabla_{B,\tau}\end{pmatrix},\quad
 F_{K,\tau}=
 \begin{pmatrix}
 F_A-K\beta\wedge\beta_\tau^*&d_{\nabla}\beta\\
 -K d_{\nabla}\beta_\tau^*&F_{B,\tau}-K\beta_\tau^*\wedge\beta
 \end{pmatrix}.
\]

这里 \(d_{\nabla}\) 用两条对角联络。一次项矩阵为下三角，
故 \(\operatorname{Tr}F_{K,\tau}^a\) 在 \(K^a\) 的系数仅有两条对角积。
\(\operatorname{Tr}(\beta\wedge\beta_\tau^*)^a
=-\operatorname{Tr}(\beta_\tau^*\wedge\beta)^a\)，
因首枚奇形式移到末尾经过 \(2a-1\) 枚奇形式。故
\[
 P_a(t,\tau)=K^{1-a}\operatorname{ch}_a\big(h(K,\tau)\big),\qquad t=K^{-1}
 \tag{1}
\]
是 \(t\) 的多项式，至多 \(a-1\) 次。系数对 \(\tau\) 的二阶喷射实解析。
在 \(t=0\) 仍有 \(P_a(0,0)=0\)。对固定的 \(\tau\)，各系数独立 \(D\)-恰当，
可在正的 \(t\) 取有限枚值插值，用紧 Kähler 底和全纯平凡性。
在 \(\tau=0,\ K=1\) 度量平坦，故两条非对角曲率均为零；
它们在固定 \(\tau=0\) 时对任意 \(K>0\) 仍为零，且
\[
 F_{K,0}=(1-K)\operatorname{diag}(F_A,F_B).
\]

## 三　线性化

在全纯局部架中，随度量变化有
\(\dot F=\bar\partial\nabla^{1,0}(h^{-1}\dot h)\)，
其中内层取诱导的自同态联络。

由 Bianchi 恒等式及迹换位，取 \(\tau=0\) 处沿 \(\sigma\) 的导数得
\[
 \partial_\tau P_a(t,0)\sigma
  =D\left(
 -\frac{i^{a-1}}{(2\pi)^a(a-1)!}
 (t-1)^{a-1}\operatorname{Tr}_B(\sigma F_B^{a-1})
 \right).
 \tag{2}
\]
对 \(t=0\) 由多项式延续。
写 \(\mathcal L_a\) 为 (2) 在 \(t=0\) 时括号内的逐点映射。
这是从自伴随场到实 \((a-1,a-1)\) 型的实线性映射，
因 \(F_B\) 为斜 Hermitian 值二形式。下一份证明所有档同时逐点满。
