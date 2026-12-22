# 第五章 · 用递减宽度的真实乘法链证明前向界

本包给出 [GENERAL-TAPERED](../../MultiplicationBudget/general-degree/GENERAL-TAPERED.md#L1-L10) 所要求的全目标精确构造，从而证明 [SECOND-TERM](../../MultiplicationBudget/general-degree/SECOND-TERM.md#L1-L22) 式 (1) 的前向界。证明沿用原稿所述的 Hernandez 链式微分、基点扣除与局部满射方法。这里另行构造链门和行内归并，直接消去互相重叠的导数，并把所有补偿幂、移位、减去基值和最高次控制的乘法都计入预算。命名空间为 `MultiplicationBudget.TaperedConstruction`。

**前向结论。** 记 \(T=\log_2m,\ V=\log_2T\)。[Forward](Forward.lean) 的 `capped_through` 表明，对所有充分大的整数 \(m\)，有一个整数 \(r<m^2\) 满足
\[
 r\ \ge\ m^2-\frac{m^2}{T+V}-48\frac{m^2}{T^2}.
\]
对每个次数不超过 \(r\) 的实多项式，均可由 \(1,X\) 出发用至多 \(m\) 次乘法精确求出。每个原始乘积的次数也不超过 \(r\)。低于 \(r\) 的目标仍使用同一个次数上界。对每个 \(s\le r\) 的整个同次系数层可应用 [Through.exact](../BudgetAsymptotics/Exact.lean)，不需要从顶层稠密性猜测较低层稠密。`real_deficit` 与 `expanded_deficit` 进一步给出
\[
 0<m^2-d(m)
 \ \le\ \frac{m^2}{T+V}+48\frac{m^2}{T^2}
 \ \le\ \frac{m^2}{T}-\frac{m^2V}{T^2}+49\frac{m^2}{T^2}.
\]
[Limits](Limits.lean) 得到 \(d(m)/m^2\to1,\ D(m)/m^2\to1,\ (D(m)-d(m))/m^2\to0\)，以及亏损乘 \(T/m^2\) 后的上极限至多 1。

[Main](Main.lean) 无条件给出 `exact_through` 与 `forward`，将 [SecondTermInputs](../Legacy4371/Connections/SecondTermInputs.lean) 的 `TwoTerm`、`Fractional`、`BoundedRemainder` 分别化为与 `ReverseBound` 等价的命题。`of_obstructions` 显式要求 `RationalObstructions`。本包尚未证明反向界。下文的长度由本包另行确定，未将 [BudgetAsymptotics](../BudgetAsymptotics/README.zh.md) 的分段数值长度及其 \(0.61\) 结论转作 \(d(m)\) 的三阶界。

## 一、链的一层如何补齐导数

令 \(w_t\) 为第 \(t\) 层仍在延伸的链数，\(w_0=a>0\)，编号为 \(0\le i<w_t\)，各层宽度不增。记
\[
 N_t=\sum_{j=0}^t w_j,\quad L_0=a,\quad
 n=N_t,\quad b=w_{t+1},\quad e=2n+b,\quad L_{t+1}=L_t+e .
\]
[Prefix](Prefix.lean) 的 `Prefix S n` 表示 \(S\) 的前 \(n\) 项系数可任意指定，较高项可以存在。以 \(S_0=\langle1,\ldots,X^{a-1}\rangle,\ Y_{0,i}=0,\ Z_{0,i}=S_0\) 开始，\(S_t\) 记录可获得的基值，\(Z_{t,i}\) 记录第 \(i\) 条链的可控一阶变动。取
\[
 c_i=\tau 2^i,\quad D_i=X^{n+b}+c_iX^n,\qquad
 C=X^n\sum_{j<b}X^j,\qquad
 Y_{t+1,i}=X^eY_{t,i}+D_iX^i .
\]
[Upper](Upper.lean) 从已能自由指定前 \(n\) 项的 \(S_t\) 选出 \(n\) 列。在这些列上，映射 \(p\mapsto([X^j]p+c[X^{j+b}]p)_{j<n}\) 于 \(c=0\) 给出单位阵。行列式连续，故可同时为有限个 \(i<b\) 选一个充分小的正 \(\tau\)，使 \(c=c_i\) 时映射仍满射。每一层可另选 \(\tau\)。

[Columns](Columns.lean)、[Layer](Layer.lean) 与 [Widths](Widths.lean) 证明
\[
 \begin{aligned}
 S_{t+1}&=S_t+\langle Y_{t+1,j}:j<b\rangle ,\\
 Z_{t+1,i}&=S_{t+1}+\langle C\rangle+D_iS_t+X^eZ_{t,i}
 \end{aligned}
\]
分别可自由指定前 \(N_{t+1}\) 与 \(L_{t+1}\) 项。新列 \(Y_{t+1,j}\) 的最低项在 \(n+j\)。对变动空间，先由 \(S_t\) 给出前 \(n\) 项，再由 \(D_iS_t\) 沿上面的满射填好 \([n+b,e)\)。模 \(X^e\) 有
\[
 Y_{t+1,j}-D_iX^j=(c_j-c_i)X^{n+j}.
\]
所有 \(j\ne i\) 对应的系数均可单独更改。剩下的 \(i\) 项用共享的 \(C\) 和其余 \(b-1\) 项补齐，包括 \(b=1\) 的情形。最后由 \(X^eZ_{t,i}\) 处理后段。

## 二、让所有方向在同一程序中实现

[Build](Build.lean)、[Variation](Variation.lean) 使用一个形变坐标 \(\varepsilon\)，另为输出的每个系数设置一个控制量。在零点取基值和各控制的一阶变动。校正门有恒等式
\[
 (A+\varepsilon G)(D+\varepsilon F)
 =AD+\varepsilon(AF+DG+\varepsilon FG).
\]
若 \(A,D,AD,F,G\) 都已可用，则 \(\varepsilon\ne0\) 时右端括号只需一次真实乘法。辅助幂须事先算出，相减前左端乘积的次数也受检查。取 \(A=X^e,\ D=D_i\)，令 \(F,G\) 的基值分别为 \(Y_{t,i},X^i\)，便得到上节的 \(Y_{t+1,i}\)。

[Available](Available.lean) 将一批已有基值 \(p_j\) 的读出乘各自自由控制量再求和，得到基值为零、对第 \(j\) 个控制的一阶变动为 \(p_j\) 的读出。[Request](Request.lean) 把所有链的变动请求向前一层分解。[Advance](Advance.lean) 先用旧层指定两因子的变动，再用新层和 \(C\) 注入剩余项。已停止的链保留其读出与全部变动。因而 [Produce](Produce.lean) 的 `produce` 一次给出所有末端对 \(F_i,G_i\)。若链停于 \(t\)，两端的基值分别是 \(Y_{t,i},0\)，变动分别可取自 \(Z_{t,i},S_t\)。每个结果的次数界为 \(B_t=4a2^t\)。令 \(\ell\) 满足 \(r\le 2^\ell\)，预备 \(1,X,\ldots,X^a\) 和每层固定幂、校正项及 \(C\) 的成本连同所有链门至多为 \(N_s+s(15\ell+1)\)，其中 \(s\) 是最大深度。

## 三、行内归并、基点扣除与局部满射

对同一深度 \(t\) 结束的连续 \(MC\) 条链，分为 \(M\) 组，每组 \(C\) 对。这里 \(C\) 表示组宽。取 \(W_t=L_t+N_t\)。[Cells](Cells.lean) 与 [Pack](Pack.lean) 为每个组内位置 \(c<C\) 以一次校正门得到
\[
 X^{cW_t}F_i+X^{cW_t+L_t}G_i+\varepsilon F_iG_i .
\]
在零点的变动恰好是前两项的变动，可连续放入 \(L_t\) 和 \(N_t\) 个独立最低项。固定移位幂及乘积可供各组复用。组内相加，组间用 \(X^{CW_t}\) 作 Horner。若 \(CW_t\le B_t\)，该行相对起点最多延伸到 \(MCW_t+2B_t\)。[Rows](Rows.lean) 的 `Fits` 对每行保留这个高次余量，要求随后各行的总长加顶部长度至少为 \(2B_t\)。

[BaseValues](BaseValues.lean) 由递推得 \(Y_{t,i}=X^i(I_t+2^iJ_t)\)，每层只要两个共享参考值。对首编号为 \(u\)、宽度为 \(g=MC\) 的行，零点基值为
\[
 X^u\left(I_t\sum_{v<g} X^{(W_t+1)v}
 +2^uJ_t\sum_{v<g}(2X^{W_t+1})^v\right).
\]
[Series](Series.lean) 和 [Subtraction](Subtraction.lean) 用二进制递推计算两条等比和并合成基值。在 [Readout](Readout.lean) 中显式减去基值。行成本上界为 \(MC+M+9C\ell+12\ell+2t+3\)，行间移位另需 \(3\ell+1\)。

记各行本身的总长为 \(R_0\)，预留顶部 \(z=an_*\)，取 \(r=R_0+z\)。[Directions](Directions.lean) 与 [AllDirections](AllDirections.lean) 按每个输出行指定一列变动。[Tail](Tail.lean) 用 \(n_*\) 次 Horner 乘法控制顶段，另计 \(3\ell+1\) 次准备及移位，覆盖从 \(R_0\) 到 \(r\) 的全部系数，包含最高项。第 \(j\) 个变动在第 \(j\) 项非零、更低项全零。更高项可以跨越后续行。[Rank](Rank.lean) 在形变坐标的增量为零时逐项解三角系统，得到满射。[Through](Through.lean) 的 `Rows.Fits.through` 把该结论交给 [Regular.realize](../BudgetAsymptotics/Exact.lean) 的实际程序接口。局部开映射给出同一个正形变参数，目标缩小后进入局部像，再在最终线性读出反向缩放。其余系数可随目标选取，未主张有全局解析选择。

## 四、整数布局与常数

[Layout](Layout.lean)、[Window](Window.lean) 和 [Round](Round.lean) 取
\[
 s=\lfloor T+V\rfloor-20,\quad k=\left\lceil\log_2(\lfloor T\rfloor^4)\right\rceil,\quad
 Q=2^k,\quad \ell=2\lceil T\rceil,\qquad
 M=\left\lfloor\frac{m-m/T^2}{(s+1)Q+1}\right\rfloor,\quad a=MQ.
\]
第 \(j\) 行取深度 \(s-j\)，\(0\le j\le k\)。每行有 \(M\) 组，组宽在 \(j<k\) 时为 \(2^{k-j-1}\)，最后一行为 1。故 \(w_t\) 在 \(0\le t\le s\) 满足 \(a/2\le w_t\le a\)，且
\[
 U=N_s=sa+M,\qquad u=U+a=(s+1)a+M,\qquad n_*=8\cdot2^{s-k}.
\]
[Fit](Fit.lean) 与 [Geometry](Geometry.lean) 在
\[
 M>0,\qquad 2k\le s,\qquad Q(s+1)^2\le2^s,\qquad
 512\cdot 2^s\le as^2,\qquad s^2\le Q
\]
下证明每行占用正确的停止链，行内移位和行后余量充分，且 \(B_s\le r\)。[Mass](Mass.lean) 和 [Bounds](Bounds.lean) 每增加一层 \(t\) 时新增长度 \(2w_tN_t\)，因此
\[
 R_0=U^2+\sum_{t=0}^s w_t^2,\qquad
 U^2+aU-a^2\le R_0\le U^2+aU.
\]
由 \(n_*\le a\) 得 \(r\le u^2\)。[Overhead](Overhead.lean) 把所有门的成本合并为上界
\[
 u+sM+n_*+1000s^2Q.
\]

[Budget](Budget.lean) 利用最终成立的参数界，含 \(T\ge256,\ 2^{30}T^8\le m,\ T^4/16\le Q\le2T^4\)，核实上述几何条件和余量。下取整后 \(m-2m/T^2\le u\le m-m/T^2\)。两项 \(sM+n_*\) 与 \(1000s^2Q\) 分别至多 \(m/(2T^2)\)，故实际成本不超过 \(m\)。[Degree](Degree.lean) 用
\[
 m^2-r\le (m^2-u^2)+ma+a^2
 \le 4m^2/T^2 +\left(m^2/(T+V)+40m^2/T^2\right)+4m^2/T^2 .
\]
展开分母后的附加项为 \((m^2/T^2)V^2/(T+V)\)，最终至多 \(m^2/T^2\)。常数 48 和 49 只作上界。

## 五、复验

依赖 [公共检查程序](../verify_package.py) 和经 `Legacy4371/verify.py` 核验的核心目录 `CORE`。[check.py](check.py) 按实际导入闭包找到 11 个 `Connections` 与 24 个 `BudgetAsymptotics` 模块，先逐一比较各自冻结清单，再从源码编译和重放，随后检查本包。在仓库根目录运行

```bash
d=$(mktemp -d)
export LEAN_NUM_THREADS=1
export MF25_REPLAY_LOCK="$HOME/mf25-4371/heavy-replay.lock"
mkdir -p "$(dirname "$MF25_REPLAY_LOCK")"
python3 -B Monograph/TaperedConstruction/check.py --core-build "$CORE" \
  --build-dir "$d/checked" --report "$d/records.json" --replay-lock "$MF25_REPLAY_LOCK"
```

重建时只比对冻结清单。`--record` 仅用于初次生成。严格编译使用 `--trust=0`、警告视为错误并关闭两种自动隐式参数。每个模块由 `leanchecker -v` 逐一重放。[Audit](Audit.lean) 对本包各声明逐条核对 `#print axioms` 和直接使用的常量。公理只允许 `propext`、`Classical.choice`、`Quot.sound` 的子集。

本次空目录编译与重放覆盖上游 35 个模块及本包 44 个模块，含 43 个证明模块与审计模块。逐条复查 887 条本地声明，其中 616 条为 theorem 条目，257 条为源码中的具名证明。647 条依赖三项标准公理，151 条无公理依赖，88 条仅依赖 `propext`，1 条依赖 `propext` 与 `Quot.sound`。按位置、名字和直接依赖重新生成的具名证明表与 [DECLARATIONS.tsv](DECLARATIONS.tsv) 字节相同。编译器和单模块指纹见 [AUDIT.json](AUDIT.json)。

| 对象 | SHA-256 |
|---|---|
| `GENERAL-TAPERED.md` | `3c42b87119a1f31706234b33a772696e767a269bc8bd4bebbfef1411031be079` |
| `SECOND-TERM.md` | `6773bcf8b9aa11b0f1253c1bab3fbb1e498c7ebbd0c055436cc5c97a586840ea` |
| 上游模块名到源码摘要的映射，排序紧凑 JSON | `5851cd980577e36152af56c3baaf502ee9b979cb8e2a7d1f2d51a340440cadac` |
| 44 个 Lean 和 `check.py` 的文件名到摘要的映射，排序紧凑 JSON | `8f8a9bd9d62b41110d710da3020add315e53af1dec67ad72fcd21df35ae5cef8` |
| `check.py` | `c2c150dc4eb7eae91d9bbcebe34c2737d086110be0dbecef8d8990823e581b98` |
| `AUDIT.json` | `592d060b9dacdbc39f20e4bbd33f872fdbefadbf26967c76605ebd71845eebe6` |
| `DECLARATIONS.tsv` | `a6a052714bb18b7606f00f6666687d6103b2a23893c761ab8aa1b73d837c9a6d` |
| 可由 `--report` 复算的逐项记录 | `60667f2399590c800ccaefae1656bb2f2c6c7b36e82c4336a812d2fe40126e40` |
