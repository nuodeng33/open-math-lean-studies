# 第五章独立数学审查　CostFlatness

研究版本为 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 [COST-STABILITY.md](https://github.com/nuodeng33/open-math-lean-studies/blob/084c682fdabdd61b3dacb44b6bfecb195a22f322/MultiplicationBudget/general-degree/COST-STABILITY.md)，原件 SHA-256 为 `8d5e67e854285f30107ada2832ae5d915e541b8912afba5e3f17493a9d151558`。冻结的 13 源和 `check.py` 按文件名到 SHA-256 的排序紧凑 JSON 摘要为 `716d3c07ff0d70c915e19466af0d7e8cf0e357c608f072ff05ca675ad561bfbe`。

**结论**　式 (2)(3)(4)(6)(9) 的第三关通过。密度支集只需在几乎处处意义下被可测集 \(A\) 包含。程序明确要求方差项可积，避免 Lean 的实值积分在不可积时默认返回零。原稿的非负方差有限，是总量 \(R\le NK\) 的必要条件。这一写法不添加支集直径、有界性或间隙条件。

`Test` 包含非空子族、\(K\ge1\)、可测性、几乎处处包含、方差可积与 \(\sigma=R/(NK)\le1\)。`Test.flat` 将误差表示成 \(e={\bf1}_A|F-K|\)，精确核对其平方积分。上游给的总费用及末端区间平方界推出 \(R\ge S+N+\int e^2\)，因此 \(u=\sqrt{\sigma}>0\)。`Test.indicator_int` 直接支配 \(K^2{\bf1}_A\)，证明 \(|A|<\infty\)，再得 \(|A|\le3N/K\)、\(\int F^2\le3NK\)。

取 \(\Delta_0=uNK\)。`box_contains` 用长度六的区间捕获 \(Q_i\) 中所有邻近行的全部质量。`box_shifts` 以六个整数平移的两倍密度控制该区间指标，每行最后一个单位长度上的密度至少 \(1/2\)。配合平移不变性和按 \(u\) 缩放的积分 Young 不等式，对任意 \(0\le w_i\le1\) 得
\[
 \sum w_i Q_i\le6K\sum w_i+24\Delta_0.
\]
全体末端指示函数和的积分是 \(\sum h_i/32\)。由其与 \(F,e\) 的交叉项估计得到 \(\sum h_i\le128Nu\)，故 \(\sum h_iQ_i\le792\Delta_0\)。

`decomposition` 将过去总密度与行费用之差拆成总密度误差、当前行均值误差、松弛、对角项及未来各行偏差。对任一所选行，
\[
 \int\rho_i\,|2F_{<i}-c_i|
 \le S_i+2+4\int\rho_i e+2\sum_{j>i}D_{ij}.
\]
这里过去和未来按原时间顺序筛选。汇总时分别使用 \(S,N\le\Delta_0\)、\(\int Fe\le2\Delta_0\)、未来总偏差至多 \((1+2\cdot792)\Delta_0\)，常数为 \(1+2+8+2(1+1584)=3181\)。每个实值积分的移项均先有可积性，几乎处处的零密度情形以各行非负性处理。

私有副本核对 230 个上游源及既有对象，Lean 4.37.1 单线程、信任级别零重编译和逐模块重放 13 份。检查 65 个具名证明、120 个常量，其中 95 个证明常量。公理限于 `propext`、`Classical.choice`、`Quot.sound`。记录摘要 `7e77909541c99d651eb583eecf6fefa5478d1fd76077ffedfb18dcb266e06b46`。

额外在包外以 `Independent.raw_flat` 从原始 \(R\le NK\)、本质支撑与有限方差等条件直接取得总高度和式 (9)，将过去项展开为所有 \(j<i\) 的所选行。严格编译及入口公理检查通过，私有重述 SHA-256 为 `b1932835b963bd57a3aa8e2ee39272cc037b02d0bd0fe76db17ef84cf5ee5231`。
