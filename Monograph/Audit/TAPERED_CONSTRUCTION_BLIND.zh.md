# 第五章分层构造的独立复现

**结论**　`TaperedConstruction` 已无条件证明充分大预算的实数精确计算下界，常数可取 48。这覆盖 `GENERAL-TAPERED.md` 的式 (1) 和所有较低次数的加强结论。Lean 用另一套逐层构造实现这个目标。原稿中特定链门、归并树和有限算例仍须按原对象另计。

## 原稿目标与冻结版本

独立重读 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 `MultiplicationBudget/general-degree/GENERAL-TAPERED.md`，SHA-256 为 `3c42b87119a1f31706234b33a772696e767a269bc8bd4bebbfef1411031be079`。以同目录 `SECOND-TERM.md` 为渐近记号参考。设 \(T=\log_2 m,\ V=\log_2 T\)，要求某一绝对常数 \(C\) 对所有充分大的自然数 \(m\) 满足
\[
 \deg p\le m^2-\frac{m^2}{T+V}-C\frac{m^2}{T^2}
 \quad\Longrightarrow\quad
 \exists n\le m,\ \operatorname{Computes}(\operatorname{inputs}(\mathbb R),n,p)
\]
对每个实系数多项式成立。这个精确计算命题蕴含同次欧氏闭包边界的下界。只在一阶微分、极限矩阵或单个首一开集上验证可达性，都还需要接到实际程序。

核对提交 `0ee89c59a7a68fb2112fa3295edaa68cd1bf1758`。逐个比较 44 份目标源与 35 份直接或间接依赖的 Git 对象内容。目标目录 `Monograph/TaperedConstruction/` 的 44 个源按路径升序，每行依次为小写源码 SHA-256、两个空格、从 `Monograph/` 开始的路径和 LF，清单 SHA-256 是 `cc51ff5e471221856755afeeceebf726e432f1c7f22a7ca62057c533b87e0d4c`。

## 数学复核

1. **逐层列的覆盖。** 原稿 (7)–(10) 对两参数取极限后按最高次项排三角阵，并后补本链缺列。Lean 的 `Starts` 要求更低次系数全零且指定项非零。设已有空间可指定前 \(n\) 项，下一层宽 \(b\)，置 \(e=2n+b\)，\(D_i=X^{n+b}+\tau 2^i X^n\)。`Prefix.upper_all` 从 \(c=0\) 时的单位矩阵出发，为这一层所有 \(i<b\) 同时选择正 \(\tau\)，使 \(p\mapsto(p_j+\tau 2^i p_{j+b})_{j<n}\) 满射。\(D_ip\) 因此可补最上方的 \(n\) 项。在低于 \(e\) 的位置，新列 \(X^eY_j+D_jX^j\) 与 \(D_iX^j\) 之差给出 \(\tau(2^j-2^i)X^{n+j}\)。当 \(j=i\) 时差列消失，`middle_block` 用一条共享的 \(\sum_{j<b}X^{n+j}\) 补回。再将旧列乘 \(X^e\) 上移，由 `Widths.side_rich` 逐层归纳。此处无需把单个层内的非零系数选择推广为所有层共同的一次选取。
2. **真实计费和次数。** 上游 `BudgetAsymptotics.Gates` 将 \(AF+DG+\varepsilon FG\) 写成 \(((A+\varepsilon G)(D+\varepsilon F)-AD)/\varepsilon\)。`Ready.layer` 同时检查 \(A,D,AD,F,G\) 可用及减法前乘积的次数。`corrected_degrees` 在符号参数的多项式环中给上界，每层容许次数 \(4a2^s\)，\(a\) 为初始宽度。实际特化时 \(\varepsilon>0\)。固定幂、对角列和基点按 `Tools`、`BaseValues`、`Series`、`Subtraction` 具体生成。基点有 \(X^i(U+2^i W)\) 的共同表达，两个参考值与几何和足以计入成本。
3. **同一个程序中的全部方向。** `Realize`、`Cells`、`Rows` 以一端承载链、另一端承载自由读出，按行拼成相邻区间。\(\texttt{Fits}\) 对每行显式要求后续行与尾段留出至少两倍该层次数上界的长度。`Fits.choose_all` 一次选出所有参数方向，`Fits.realize` 将它们装入共同程序。扣除基点使中心输出为零，`Fits.through` 用尾段补全包括最高次在内的剩余方向。`full_of_starts` 逐次消去低位得到固定变形坐标的真实微分满射。上游 `Regular.realize` 再以实局部满射和标量缩放得到每个目标，零多项式和低次多项式也在这一论证中。
4. **取整与误差。** Lean 取 \(s=\lfloor T+V\rfloor-20\)。记 \(a=M2^k\)，\(U=(s+1)a+M\)，\(r\) 为排布长度加尾段。\(M\) 从 \((m-m/T^2)/((s+1)2^k+1)\) 向下取整。`Geometry.target_bounds` 给 \(U^2\le r+Ua+a^2\) 和 \(r\le U^2\)。`Window.budget` 验证含 \(sM+8\cdot 2^{s-k}+1000s^2 2^k\) 开销的总成本不超过 \(m\)。以 \(S=m^2/T^2\) 记误差尺度，`used_square` 给 \(m^2-U^2\le4S\)，`active_square` 给 \(a^2\le4S\)，`active_product` 给 \(ma\le m^2/(T+V)+40S\)。相加得常数 48，展开分母后常数为 49。\(r\) 是整套程序共同的次数上界，不能将其替换成每个低次输入的实际次数。

## 重建记录与结论边界

接续独立复现目录中的 `check.py` 运行记录。该次复现以空的包编译目录为起点，使用私有 `Legacy4371` 旧核，核源码指纹为 `987529b58cb5ff4d43152c9d2b4f3c43e099f4c5927b617cccd55462bdc6961c`。逐行回查 24 个 `BudgetAsymptotics`、11 个 `Connections` 以及本包 44 个模块的编译和重放集合，79 个模块一一对应。编译器为 Lean 4.37.1（`6be762c4573d467cf3159beda61a8e74cc269a36`），mathlib 为 `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。单线程使用 `--trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false`，逐模块 `leanchecker -v`。检查脚本 SHA-256 为 `c2c150dc4eb7eae91d9bbcebe34c2737d086110be0dbecef8d8990823e581b98`。核对记录与冻结源及具名清单一致。43 个证明模块和 1 个审计入口共检查 887 个常量，其中 616 个定理常量，257 个源码具名证明。`collectAxioms` 与 `#print axioms` 逐项核对，公理均在 `propext`、`Classical.choice`、`Quot.sound` 内。

另外仅导入 `TaperedConstruction.Main`，外部重述实精确计算、带共同次数上界的全覆盖、实际缺额上界、展开上界、\(d/m^2\to1\)、\(D/m^2\to1\)、\((D-d)/m^2\to0\) 及 `TwoTerm ↔ ReverseBound`，8 项严格编译均无诊断。\(m^2-d(m)\) 与 \(D(m)-d(m)\) 分别处理。`two_term_iff_reverse` 把两项渐近式归约到反向界，`of_obstructions` 仍以 `RationalObstructions` 为前提。本批不认证反向估计、分段方案的具体常数或原稿 §七 的独立数值算例。
