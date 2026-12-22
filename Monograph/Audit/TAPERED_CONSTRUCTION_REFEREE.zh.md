# 第五章分层构造的独立数学审查

## 范围和结论

审查原稿为 `084c682fdabdd61b3dacb44b6bfecb195a22f322:MultiplicationBudget/general-degree/GENERAL-TAPERED.md`，文件 SHA-256 为 `3c42b87119a1f31706234b33a772696e767a269bc8bd4bebbfef1411031be079`。在读原稿后，独立检查 `Monograph/TaperedConstruction` 的 44 份 Lean 源文件，按 `LC_ALL=C sha256sum *.lean | sha256sum` 得到清单摘要 `fa715cfe28e3c84d41dd6e631e1286ff5d466bf93658fd8ffbd6876c834ae8ed`。本次第三关审查涵盖数学含义与证明路线，未重做第四关的独立编译、公理扫描和内核重放。

原稿 (1) 与其后关于所有实多项式精确计算的加强句均得到证明。Lean 采用另一套分层构造，给出了常数 48。原稿 (3)–(6) 中的树归并、参数选择和后续校正列没有逐式移植，因此本结论不能用来为原稿全部中间公式背书。未发现影响 (1) 或精确计算结论的量词、计费或次数漏洞。

## 接口与量词

记 \(T=\log_2 m,\ V=\log_2 T,\ L=m^2/(T+V),\ E=m^2/T^2\)。`Forward.lean` 中的 `capped_through`证明对一切充分大的自然数 \(m\)，存在同一个自然数 \(r\) 满足
\[
 m^2-L-48E\le r<m^2,\qquad \mathrm{Through}(m,r).
\]
对每个实多项式 \(p\)，只要 \(\operatorname{natDegree}(p)\le r\)，就有某个 \(n\le m\) 以及从 \(1,X\) 起步的真实计算。普通乘法的原始乘积受共同上限 \(r\) 约束。低次输入也使用这一上限，未断言其所有乘积次数均不超过该输入自身次数。包含零多项式、常数和低次输入。`real_evaluation` 直接给出原稿所述实数阈值下的精确计算，无需极限逼近或额外线路存在假设。`Through.le_boundary` 把这一结论传递到原定义的 \(d(m)\)。

`real_deficit` 给出 \(0<m^2-d(m)\le L+48E\)，`expanded_deficit` 给出 \(m^2-d(m)\le m^2/T-m^2V/T^2+49E\)。后者使用的精确余项为 \(EV^2/(T+V)\)，最终由 \(V^2\le T\) 控制。`Limits` 还推出 \(d(m)/m^2,D(m)/m^2\to1\)、\((D(m)-d(m))/m^2\to0\)，以及任意正 \(\varepsilon\) 下最终 \((m^2-d(m))T/m^2<1+\varepsilon\)。`Main` 补齐 `ExactThrough` 和 `Forward`，将双边二项式、分式和有界余项版本各自等价到 `ReverseBound`。反向界仍未在此包证明，`of_obstructions` 显式假设 `RationalObstructions`。

## 逐段核对

1. **真实乘法和校正。** `Build.gate` 收取一次普通乘法。`Build.step` 要求已有 \(A,D,AD,P,Q\)，并检查原乘积 \((A+\epsilon Q)(D+\epsilon P)\) 的次数。对非零 \(\epsilon\)，扣除 \(AD\) 并除以 \(\epsilon\) 得 \(AP+DQ+\epsilon PQ\)，只发生一次收费乘法。`merge` 顺序串接并以预算不等式约束成本。`Build.output` 和 `Build.true_output` 接回 `BudgetAsymptotics.Circuit` 的实际线路，未把 \(\epsilon=0\) 的简化值直接当成免费寄存器。

2. **参数和列独立。** `Weights` 把 `none` 留给 \(\epsilon\)，`some i` 表示第 \(i\) 个常规自由参数。`inject` 的自由线性组合在原点为零，对指定参数求导得到源寄存器的基值。源自身的导数项乘上原点为零的参数后消失。`Ready` 保留此前寄存器，`Allowed`、`Split.execute`、`Split.finish` 分离当前门前后可用的注入。不同目标列可同时指定，未假设同一注入在不同位置可以独立重复使用。

3. **层内消元。** 旧前缀长 \(n\)，新增 \(b\) 条活动链。设 \(e=2n+b,\ c_i=\tau2^i,\ D_i=X^{n+b}+c_iX^n\)，新源为 \(X^eY_j+D_jX^j\)。在次数 \(<e\) 处减去 \(D_iX^j\)，得到 \((c_j-c_i)X^{n+j}\)。当 \(j=i\) 时这是一列零。`middle_block` 先取公共对角列 \(\sum_{j<b}X^{n+j}\) 的 \(f(n+i)\) 倍，再对各 \(j\ne i\) 补差值，恰填满中间的 \(b\) 行。`difference_column` 对相等指标单独验证零项，未把分母为零的式子消去。上方 \(n\) 行采用 \(q_k+c_iq_{k+b}\)，在 \(\tau=0\) 已可逆，通过有限个行列式的连续性选全层共同的正小 \(\tau\)。低端原有 \(n\) 行、这两个新块与前一层导数平移共同给出 `lower_prefix`、`side_prefix`。这里 `Starts` 指最低非零次数，`Prefix` 允许更高次项存在。消元只限制指定行，实际程序没有免费截断操作。

4. **末端组装与满秩。** 各链末端将长度 \(L_t\) 和 \(N_t\) 的两个块用一次校正门组合。`BaseValues` 用 \(Y_j=X^j(A+2^jB)\) 的递推共享基值。`Series`、`Subtraction` 构造组装所用的几何和并计费，最后扣除原点基值。`Fits` 逐行控制单元宽度及相邻组预留的次数，行帽为 \(4a2^t\)。末端自由块包含全局最高次 \(r\)，故在原点为零的映射上取得从 0 至 \(r\) 的 \(r+1\) 个导数首项。`full_of_starts` 从低到高三角求解。引用的 `Full.rescaled` 把 \(\epsilon\) 也列入局部反演，取正小的特化值，并缩小目标后用自由数乘恢复原值。此步骤给出实数模型中的实际计算。

## 计数交叉检查

Lean 使用 \(s=\lfloor T+V\rfloor-20,\ k=\lceil\log_2(\lfloor T\rfloor^4)\rceil\)，
\(M=\left\lfloor(m-m/T^2)/((s+1)2^k+1)\right\rfloor,\ a=M2^k\)。第 \(j<k\) 组有 \(M2^{k-j-1}\) 条深度 \(s-j\) 的链，最后一组有 \(M\) 条深度 \(s-k\) 的链。令 \(w_t\) 为深度至少 \(t\) 的条数，\(N_t=\sum_{u=0}^t w_u,\ U=N_s=sa+M,\ H=U+a\)。每增加一层，铺开的总长增加 \(2w_tN_t\)，恰为 \(N_t^2-N_{t-1}^2+w_t^2\)。初值为 \(2a^2\)，故 `Mass.lean` 中 `Rows.length_eq` 的总长是 \(B=U^2+\sum_{t=0}^s w_t^2\)。末端预留 \(q=8\cdot2^{s-k}\) 个宽 \(a\) 的块，得到 \(r=B+qa\)。

`Geometry.target_bounds` 给出 \(H^2\le r+Ha+a^2\) 及 \(r\le H^2\)。实际计费由 \(H+sM+q+1000s^2 2^k\le m\) 控制。`Window` 的全部条件最终成立，未给出从 \(T=256\) 起一律有效的具体阈值。`Degree` 将 \(m^2-H^2\)、\(a^2\)、\(ma\) 分别界为 \(4E,4E,L+40E\)，三者相加得到 48。我另以整数计算代入 \(m=2^T,\ T=256,512,1024,2048\)，复核组宽、层计数恒等式、预留空间、预算和损失不等式，与上述推导一致。有限样例只用于查错，渐近结论依赖一般证明。
