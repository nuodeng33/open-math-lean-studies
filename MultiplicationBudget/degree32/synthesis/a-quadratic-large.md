# A 图二次项严格主导时的大半差

固定 [A 图的四次换号除子](a-quartic-exceptional.md) \(\Sigma\) 的泛点。在无序域的一个延拓位上，设 \(v(K_{\rm raw})\) 奇且
\[
  v(a_{\rm raw})/2<\min(0,v(b_{\rm raw})/3).
\]
规范原值群为 \(\mathbb Z\)。临时取 \(\rho^2a_{\rm raw}=1\)，保持原标度，令 \(n=v(\rho)>0\)。在[物理缩放](a-joint-amplitude.md)中 \(a=1,\ b\to0\)，
\[
 K=\rho^8K_{\rm raw},\quad u=\rho^{14}u_{\rm raw},\quad
 w=\rho^{15}w_{\rm raw},\quad \ell=\rho^{12}\ell_{\rm raw}.
\]
\(S_j,R_j\) 为物理标签，分别带 \(\rho^{16-j},\rho^{32-j}\)。写
\(q=S_{13}-4b,\ J=S_{11}-3S_{13}S_{14}/4\)。由泛点独立性，\(S_{13},J\) 的阶为 \(3n,5n\)。

**命题。** 不可能同时有
\[
          |K|>1,\qquad \max(|u|,|\ell|)\le |K|^{3/2}.
\]
对剩余次数没有要求。

## 证明

取[统一方程](a-uniform-axis.md)中的 \(\epsilon=1/\sqrt K,\ \alpha=\epsilon^{-3},\ \delta=1\)。此时 \(\epsilon\to0\)。\(v(K)\) 仍是奇整数，\(u,\ell\) 阶为整数，所以 \(U,L\to0\)。\(w\) 的阶可能是半整数，因此只能先用统一上界给出 \(W\) 整。第 3 行在 \(G\) 整时给 \(3W\to0\)，第 2 行在 \(G\) 有极点时除 \(G\) 给 \(2W\to0\)。

设
\[
  N=\max\{|\epsilon S_{13}|,|W|,|xy|:
            x\in\{\epsilon,U,L\},\ y\in\{q,J\}\},
\]
取范数为 \(N\) 的元素 \(\eta\)。第 0 行乘任意这样的 \(x\) 得
\(xJ=3xq+o(N)\)。事实上，原行除去 \((3q-J)/4\) 外的项，要么含 \(q,J\) 之一及其他小因子，要么含 \(UW\)，要么含 \(\epsilon\) 及物理权至少 3 的标签积。特别地 \(\epsilon J=o(N)\)，故 \(\epsilon q=o(N)\)。

记
\[
 (Z,Y,Q,B)=\operatorname{res}\big((\epsilon S_{13},W,Uq,Lq)/\eta\big).
\]
它们不全为零。[精确程序](a_quadratic_large.py)对第 2 至 6 行及 \(C=GE_3+2E_4+E_5\) 按 \(G\) 的每次幂核对单项。各系数的项均含 \(W\)、上述某个 \(xy\)，或 \(\epsilon\) 及物理权至少 3 的标签积。最后一类在该尺度上仅 \(\epsilon S_{13}\) 需要保留，程序也逐项检查了这一点。

若 \(G\) 整，写 \(x=\operatorname{res}G\)。第 1 行乘 \(q/\eta\) 得 \(3B=(2x-1)Q\)。第 2 至 6 行除 \(\eta\) 后为
\[
\begin{aligned}
 0&=3B/4+(2x-1)Y+3Z/8,\\
 0&=-6B-3Q/4-xZ+3Y-5Z/4,\\
 0&=(x^2-x+1/8)Q+(4x^2+2x-1/2)Y+(x^2/2-x/2+1/16)Z,\\
 0&=(-2x^2+x/2)(Q+4Y),\\
 0&=(-2x^2+x/2-1/4)Q+(-8x^2+2x)Y+(4x^2-x)Z.
\end{aligned}
\]
第一式给 \(3Z=-2(2x-1)(Q+4Y)\)，第四式随即给 \(x(4x-1)Z=0\)。最后一式迫 \(Q=0\)。若 \(Y\ne0\)，只可能 \(x=0,1/4\)，分别代入头两式均矛盾，故全零。

若 \(G\) 有极点，\(C\) 的二次项恒消失。将 \(qE_1,E_2,E_3,C\) 各除 \(G\eta\)，剩余依次给
\[
       2Q=2Y=-Z=0,\qquad -9Z/4-9Q/4+9Y-6B=0 .
\]
亦矛盾。[Lean](AQuadraticLarge.lean)核验两个剩余系统，物理赋值与多项式到剩余系统的推导使用书面证明及上述脚本。

本命题单独不控制 \(u,\ell\) 超过此尺度或 \(K\to0\) 的情形。
