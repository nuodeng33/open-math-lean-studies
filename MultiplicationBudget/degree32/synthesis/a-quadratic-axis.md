# 二次项主导时补齐另一个位移上界

沿用[二次项物理图](a-quadratic-large.md)的假设与符号，设 \(v(K_{\rm raw})\) 奇。取[统一尺度](a-uniform-axis.md)
\[
 B_*=\max(|K|,|K|^{3/2},|\ell|,|R_{15}|).
\]
**定理。** 即使 \(b\to0\)，仍有 \(|u|\le B_*\)。结合已有的 \(|w|\le B_*\)，两个位移都受控。不要求剩余次数为奇。

反设 \(|u|>B_*\)，取 \(\alpha=u\)，故 \(U=1\)，\(\epsilon,W,L,r,\delta\to0\)。记 \(S=S_{13}\)，所以 \(J=o(S)\)。写
\[
       D=\max(|L|,\sqrt{|\delta|},\sqrt{|\epsilon|}).
\]
第 0、1 行分别以固定斜率 2 解 \(W,G\)，第二次解可以使用第一次的结果。下面给出取首项需要的全部权表。[程序](a_quadratic_axis.py)把标签换成 \(b=(S-q)/4,\ S_{11}=J+3S S_{14}/4,\ R_j/\alpha=r\rho^{15-j}\bar R_j/\bar R_{15}\) 后，检查原行的每一个单项。此处 \(j<15\)，以独立变量代表带 \(\rho\) 的比值。

|权| \(\epsilon\) | \(W\) | \(L\) | \(G\) | \(\delta\) | \(J\) | 第 0 至 6 行最低权 |
|---|---:|---:|---:|---:|---:|---:|---|
|\(A_3\)|3|1|1|2|2|−1|1,2,3,2,4,4,3|
|\(A_2\)|2|1|1|2|2|0|1,2,2,2,3,3,3|
|\(A_1\)|1|1|1|1|1|0|1,1,1,1,2,2,2|

表外权为零。除第 1 行外，每项还含 \(W,r,q,J\) 之一，或同时含 \(\epsilon\) 和一个奇数下标的 \(S_j\) 标签。取剩余时所有权零但趋零的多余因子均可舍掉。

## 1. \(|\epsilon|\le D^3\)

此时 \(D\) 由 \(|L|\) 或 \(\sqrt{|\delta|}\) 唯一取得，因 \(2v(\ell_{\rm raw})\ne3v(K_{\rm raw})\)。相应取 \(d=L\) 或 \(d^2=\delta\)。设
\[
 P=\max(|q|,|r|,D|J|,|\epsilon S|/D^3),\quad |\eta|=P.
\]
由 \(A_3\) 和上述额外因子，第 0 行给 \(W=O(DP)\)，第 1 行再给 \(G=O(D^2)\)。其余行最低权 \(h\) 给尺度 \(D^h P\)。这里若只见 \(\epsilon S_j\)，以 \(\epsilon S_j=O(D^3P)\) 一起计。令
\[
 (Q,R,H,Z)=\operatorname{res}\big((q,r,dJ,\epsilon S/d^3)/\eta\big),\qquad
 X=\operatorname{res}(\epsilon/d^3).
\]
有 \(XH=0\)，因为 \(dJ=o(S)\)。注意 \(Z\) 即便在 \(X=0\) 时也可能非零。写 \((l,c)=\operatorname{res}(L/d,\delta/d^2)\)。第 0、1 行给
\[
 \operatorname{res}(W/(d\eta))=(H(l^2+c/4)-Rl)/2,\qquad
 \operatorname{res}(G/d^2)=l^2+c/2.
\]
代入第 2、3、5、6 行并用 \(XH=0\)，得以下各列全零。

|行|\((l,c)=(1,0)\)|\((l,c)=(0,1)\)|
|---|---|---|
|2|\(-Z/4-XR-3XQ/4+Q\)|\(-Z/4-XR-3XQ/4\)|
|3|\(-3R-3Q+4H\)|\(-R/2-3Q/4\)|
|5|\(-Z-2XR-3XQ-4Q\)|\(-Q/4\)|
|6|\(-2Q-4H\)|\(-H\)|

两列各自迫使 \(Q,R,H,Z\) 全零，矛盾。

## 2. \(|\epsilon|>D^3\)

改取 \(P=\max(|q|,|r|,|S|)\)，令 \(Q,R,Z\) 为相应归一剩余。按 \(A_2\) 有 \(W=O(DP),G=O(D^2)\)。第 2 行除 \(\epsilon\eta\) 总给
\[
                      -Z/4-R-3Q/4=0.                    \tag{1}
\]
确实，不含 \(\epsilon\) 的项至少有权 3，有 \(\epsilon\) 的项除掉它后只需保留权零项。

若 \(|L|=D\)，则 \(W/(L\eta)\) 剩余为 \(-R/2\)。第 4、5 行中不含 \(\epsilon\) 的项至少有权 4，其余除 \(\epsilon L\eta\) 后只剩
\[
                 5R/2+3Q=0,\qquad -Z-2R-3Q=0.       \tag{2}
\]
联合 (1) 即矛盾。

若 \(|L|<D,\ |\delta|>|\epsilon|\)，则 \(D^2=|\delta|\)。由 \(\delta r=R_{15}\epsilon^3\)，有 \(|r|\le |R_{15}|\ll |S|\)，故 \(R=0\)。第 3 行除 \(\delta\eta\) 给 \(-3Q/4=0\)，再用 (1) 即矛盾。

以下只有 \(D^2=|\epsilon|\) 且 \(|L|<D\)。若 \(|L|>|\epsilon|\)，则 (2) 依然成立。具体取 \(|L|=|\epsilon|^\lambda,\ 1/2<\lambda<1\)。权 \(A_2/2,A_1\) 之间按此 \(\lambda\) 线性插值，第 0 行先得 \(W=O(|L|P)\)，第 4、5 行再得尺度 \(|\epsilon L|P\)。能留下的项必须同时达到两端下界，程序核对其首式与 (2) 相同。

最后设 \(|L|\le|\epsilon|\)，记 \(d_0=\operatorname{res}(L/\epsilon),\ m=\operatorname{res}(\delta/\epsilon)\)。用 \(A_1\) 得 \(W/(\epsilon\eta),G/\epsilon\) 的剩余为 \(-d_0 R/2-3mQ/8,(m-1)/2\)。除 (1) 外，第 3、5 行给
\[
\begin{aligned}
 0&=3R/2+3Q-m(R/2+3Q/4),\\
 0&=d_0(-Z-2R-3Q)+5Z/2+4R+3Q+m(-3Z/2-R+9Q/4)-m^2Q/4 .
\end{aligned}
\]
当 \(m=0\)，第 4 行另给 \(d_0(5R/2+3Q)-15R/8-15Q/4=0\)。消去 \(R,Z,d_0Q\) 得 \(15Q/2=0\)。当 \(m\ne0\)，同样由 \(\delta r=R_{15}\epsilon^3\) 得 \(R=0\)。此时 \(Z=-3Q,\ mQ=4Q\)，第 5 行迫 \(37Q/2=0\)。两种情况都与最大值矛盾。

[Lean](AQuadraticAxis.lean)逐个核验五组剩余系统的消元。单项界与各行取首项由程序和书面论证负责。
