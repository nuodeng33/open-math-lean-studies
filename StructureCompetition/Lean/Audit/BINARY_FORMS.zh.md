# 第九章实对称二元型证明记录

研究稿取 `084c682fdabdd61b3dacb44b6bfecb195a22f322:StructureCompetition/BINARY-FORMS.md` 及 `BINARY-CLASSIFICATION.md`，命名空间 `StructureCompetition.BinaryForms`。本包在实二元齐次系数空间允许任意同次微扰，与全张量模型分开。

## 第一批 10 个模块

`Core, Bombieri, Powers, Circle, Spectral, Local, Normalize, Adjacent, ProductGap, Determinant`，入口 `StructureCompetition.BinaryForms.Determinant`。按文件名排序，逐行取 SHA-256、两个空格、文件名及 LF 后，清单 SHA-256 为 `d3527a32eb63161fa29735e00a3693650e1384d1b20a1e6cdec03abf8984217d`。固定 Lean 4.37.1 与 mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`，以 `--trust=0` 配合警告视为错误、禁用两种自动隐式参数逐源构建。10 次编译无诊断，95 项 `#print axioms` 均在三标准公理子集内，单线程独立 `leanchecker -v` 逐模块 10 次均通过。

**空间与范数。** `Form d P` 对一元多项式要求自然次数至多 \(d\)，将第 \(j\) 项系数解释为 \(x^{d-j}y^j\) 的系数。一元次数不足 \(d\) 时保留垂直射影点，`hom_vertical`、`hom_affine` 分别给出实际取值。`period` 为 \((-\pi/2,\pi/2]\)，恰好保留一个垂直代表。`energy_eq` 给原始 Bombieri 平方范数，`pair_atom`、`projection_nearest` 给纯幂再现及对称秩一锥上的最近点与距离公式。`normalize_iff` 证明非零点的比值局部极小等价于谱归一化后的谱球内平方范数局部极大。邻域用平方 Bombieri 距离小于正实数定义。

**两条严格不等式。** 原稿用复高斯矩。本包另从系数算术证明。取 \(D\ne0\)，一元次数至多 \(d-2\)，写 \(X\) 为 \(y/x\) 的仿射坐标。记 \(w_i=\binom di\)，\(b_i=[X^i](XD)\)。对 \(i+2\le d\)，有 \(w_iw_{i+2}<w_{i+1}^2\)，故
\[
 2b_i b_{i+2}/w_{i+1}\le b_i^2/w_i + b_{i+2}^2/w_{i+2}
\]
并在 \(b_i\ne0\) 时严格。最高端的单独一项由 \(D\) 的次数界处理，严格见证取 \(i=1+\deg D\)。相加得 `product_gap` 即 \(\|xyD\|_B^2-\langle x^2D,y^2D\rangle_B>0\)。`determinant_identity` 进一步证明对任意两个实线性型 \(A=ax+by,\ B=cx+ey\)，
\[
 \|ABD\|_B^2-\langle A^2D,B^2D\rangle_B
 =(ae-bc)^2(\|xyD\|_B^2-\langle x^2D,y^2D\rangle_B).
\]
`independent_gap`、`nonreal_gap` 因此覆盖线性型独立时原稿重根与非实根论证所用的两条严格能量比较。这一批尚未把比较回接到可行的二阶扰动，也未据此宣称临界根或分类主定理。
