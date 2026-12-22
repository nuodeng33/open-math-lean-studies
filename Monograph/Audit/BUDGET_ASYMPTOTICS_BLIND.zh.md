# 第五章大预算分段长度与程序接口的独立复核

**结论**　冻结的 28 个模块、直接上游和七个外部目标全部通过。无条件的 $0.613$ 下极限与二项式展开以构造给出的**整数长度** $R(m)$ 为对象。把这个长度落实为可计算次数，仍需 `Wired m` 的实际证书。以下区分已证明的数值命题、条件性构造和原问题的最大次数。

## 输入

先独立读取 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 `MultiplicationBudget/general-degree/` 中三份原稿，再检查 `54198d96349e62652809f352cd2f8ec50d244b3e` 的 `Monograph/BudgetAsymptotics`。原稿 SHA-256 如下。

|原稿|指纹|
|---|---|
|`SEGMENT-TRANSFER.md`|`78d1991283ff8a235700ac43bdd63277b42562011eae92924710ad8674939e14`|
|`TRANSFER-FRONT.md`|`d576f6318191fd6322b6838829ca66fefae03131c9d44a1ec714cf150101ba24`|
|`SECOND-TERM.md`|`6773bcf8b9aa11b0f1253c1bab3fbb1e498c7ebbd0c055436cc5c97a586840ea`|

原文用 $T$ 表示的量并不处处相同。以下采用 Lean 的记号 $T=\log_2m$、$V=\log_2 T$，分段稿的取整对数为 `level`。原文 `TRANSFER-FRONT` 定义的 $d_{\rm all}$ 要求所有较低次数也精确可算，`SECOND-TERM` 的 $d(m)$ 是同次实系数闭包问题。这两个边界和本批证明的整数长度分别核对。

## 数值与程序

1. `Dyadic` 由上取整确定深度，代入得到相位 $D\in(2/9,4/9]$。`Profiles`、`Selection` 和 `Rounded` 选取右端点第一次达到该相位的行。相邻边界处按左开右闭处理。八行的七个宽度和上界与原表逐项一致。
2. 另以编写的 Python 有理数程序从 `TRANSFER-FRONT` 的表格取数，对照 Lean 常量，重算 $N,\sum w_i^2,L=uN+N^2-\sum w_i^2$ 及每一行的 $\lambda_j$ 之和。复核逐层倍增、端点宽度和容量余量，以及原稿 16 个端点向下取整到 $10^{-4}$ 后的有理幂不等式。再独立复算 Lean 的 8 对有理对数下界 $a/b$，检查 $2^a l^b\le1$ 以及所有切线端点。16 个切线值最小为 $104555/170496$，在从零计数的第 4 行左端 $11/32$，大于 $613/1000$。这是常数检验，不包含原表中 16 个矩阵行列式。
3. `Phase` 用 $\log_2(D/l)\le(3/2)(D/l-1)$ 及向下弯的二次函数给出整个闭区间下界。`Cost`、`Reciprocal`、`Signal` 等处理预算保留和取整误差。`Lengths` 从自然数计数推导 $B'=U^2+(H_0-H_2)a^2,\ B=B'+aU$。成本估计只在相位有效、预算充分大时应用。
4. `Placement` 中 $L=M\lceil B'/(GM^2)\rceil+W_{\max}$ 与原稿的外层取整一致，因 $W_{\max}$ 为 $M$ 的倍数。末段长度使用 $a_0\lceil4\beta/a_0\rceil$，且在 `Room` 条件下 $\beta q$ 等于容量。`Loss` 和 `Degree` 将整数放置的额外长度带进误差界。`Segment.degree_liminf_strong` 给出
$$
  \liminf_m\left(\frac{m^2}{m^2-R(m)}-T-V\right)\ge 613/1000 .
$$
同时 `degree_deficit` 给出最终正分母与显式双侧界。`Segment.two_term` 的对象为 $m^2-R(m)$，误差为 $O(m^2/T^2)$。实际 $d(m)$ 的三种表达在上游 `Connections.SecondTerm` 中证明了等价性。
5. `Gates` 在符号层和实际程序层都收费。`Schedule.step` 要求 $A,D,AD,F,G$ 已经可用，并对减去固定项之前的原始乘积设次数上界。`specialize` 要求变形参数取值非零。`Capped.computes` 回到旧核乘法模型，不截断高次项。`Horner`、`Quadratic` 无条件证明每个 $m$ 下所有次数不超过 $(\lfloor m/2\rfloor+1)(\lfloor(m+1)/2\rfloor+1)$ 的目标都可精确计算，含零多项式。中间次数限制作用于这一公共上界。
6. `Circuit.Regular` 要求符号程序存在、输出次数有界、中心值为零，且固定变形参数的微分满射到全部 $r+1$ 个系数。`LocalImage` 把控制变形参数的坐标也加入，证明局部开像后先固定一个正的参数，再对任意目标缩放。`Regular.realize` 由此得出同一符号程序和同一变形参数可覆盖所有目标。这里没有给出全局解析的权重选取函数。`Wired.through` 和 `bound_from_wiring` 中的 `Wired` 要求把符号程序真正做至 $R(m)$，并核对原始乘积的次数限制、预算及满秩条件。在此条件下，充分大预算可达
$$
 m^2-\frac{m^2}{T+V+612/1000}.
$$

## 机器复现

以冻结提交导出源码，私有 WSL 空目录调用原包 `check.py`，复用本人独立复验的旧核。验证器从源重建并逐项重放 `Connections.SecondTerm` 和本包 28 个模块。依赖源指纹 `112ca74c6c8029f939c0f16aade4fb4648beecd2ca9d2e8e6ae365fb5888d186`。按路径升序连接小写源码 SHA-256、两个空格、从 `Monograph/BudgetAsymptotics/` 开始的路径和 LF，本包 28 份源码清单 SHA-256 为 `a3f0c046f75b1d38289151e181eeb475e28cafe54c6f86f721c95d161dfaefec`。验证器 `check.py` 的 SHA-256 为 `f7ac2a8f84c16b119cd7363985fe42cd4278e1e5275ff0c521e1a647ab25c2b4`。

Lean 4.37.1 提交 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。单线程逐源 `lean --trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false`。`collectAxioms` 和逐项 `#print axioms` 对照一致。全包 454 个不同常量，含 320 条定理常量和 143 个源码具名证明，公理限于 `propext`、`Classical.choice`、`Quot.sound` 的子集。`leanchecker -v` 日志逐模块核对通过，重新生成的两份审计记录与冻结记录一致。另写仅导入 `BudgetAsymptotics.Main` 的外部文件，直接重述二次下界、两种全覆盖、相位常数、长度下极限、二项式及最终条件推论，七个目标无警告通过。

## 尚未包含的数学工作

本批未由八组行列式及复制、对角补偿、分段置入和固定项扣除直接构造最终 `Wired m` 证书。原稿 `SECOND-TERM` 中无中间次数限制的反向估计涉及普通门、采样和加法集的论证，也没有在本包中获得。不能从本批直接宣布原问题的最大次数已有无条件两项渐近式。
