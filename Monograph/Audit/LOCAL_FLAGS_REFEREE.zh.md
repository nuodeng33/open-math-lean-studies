# 第五章独立数学审查　LocalFlags

对照研究提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 [LOCAL-FLAG.md](https://github.com/nuodeng33/open-math-lean-studies/blob/084c682fdabdd61b3dacb44b6bfecb195a22f322/MultiplicationBudget/general-degree/LOCAL-FLAG.md)，原件 SHA-256 为 `e228fe518b830b337183564375d0b0e1c0f18d9f9537a248fc58f6365ffb57c3`。冻结的 20 份 Lean 源和 `check.py` 按文件名到 SHA-256 的排序紧凑 JSON 摘要为 `5277cad32c4c15d2237b1776326ba91b3af892be57eb80bf0f60f5f496e02cbf`。

**结论**　普通步费用、低位两次选择、阈值和密度端例通过第三关。终端 `local_flag` 以保持旧枢轴和被选两次数之和的下一步状态作为特选步的输出。实际两条输入线的 `Leading` 证据在底层构造中使用，终端没有将它们作为独立字段返回。下文另以包外调用严格验证该较强结论，标明两种接口各自的范围。

## 费用与剩余选择

程序下标 \(i\) 指旧正枢轴有 \(i+1\) 个的时刻。表 \(D_0\) 包含零，计费集合 \(D\) 只含正枢轴。对高低两个实际输入次数 \(a\ge b\) 和唯一新枢轴 \(z\)，`missing` 取 \(0<v<b\)、\(z<a+v\)、\(a+v\notin D_0\) 的旧枢轴。实际乘积首项保证 \(a+b\le z\) 或 \(a+b\in D_0\)，排除错计 \(v=b\) 的情况。`counts` 给
\[
  \ell+|D_0\cap[0,a]|+|\mathrm{usable}|=2|D_0|,
 \quad
 \mathrm{usable}=\{v\in D_0:v\le b,\ a+v\le z\ {\rm 或}\ a+v\in D_0\}.
\]
`Data` 只要求乘积在 \(z\) 以上满足旧表的行约束，即使乘积退回旧空间也成立。第一输入固定后，第二输入非零微分的最高次严格小于 \(b\)，且属于可用集合。两条输入都已归一化，因此两个秩上界各少一个标量位置。将这两个上界与 `ordinary_pair` 的联合秩下界对接，`Data.account` 给 \(\ell+p+q\le c\)，其中 \(c=\mathrm{loss}(\top,i)\)，\(p,q\) 是两个秩上界的未用量。

`threshold` 取 \(\beta=\min(b,z-a)\)，自然数减法在 \(z\le a\) 时截为零。`normalized_choices` 将可选首项计数提高到相应微分秩加一。`Data.second_low` 区分 \(\beta=b\) 和 \(\beta<b\)。后一种在固定第一输入后再冻结可用的高行，`Data.frozen` 保证其它高行的微分也消失。于是至多损失 \(q\) 个低位选择。第一输入选择集先定，第二输入选择集可依第一选择改变，两次预算统一。去掉零枢轴仅取与正行集合的交，允许的缺项数不增。若正低位行数 \(m>c-\ell\)，两次集合均非空，\(p+q\le c-\ell\)。其余情形容许集合为空，符合原稿的空泛端例。

## 同一前缀与密度

`Data.pairs` 的第二次选择在仍固定第一条线的方向空间中进行。`paired_up` 把剩余域上的估值与原估值复合，`lifted` 保留了所选的两个首项。`use_pair` 才调用 `operations` 在同一估值环内生成下一张表。普通步和每个特选步分别都有可行延拓，原文没有要求把互斥的不同候选同时放入同一后继状态。

`Selection.threshold_cost` 给 \(|\{v\in D:v>\beta\}|\le\ell\)。当 \(b=0\) 或 \(z\le a\) 时，`Selection.exception` 给 \(\ell\ge i+1\)。当 \(a<z\le2a\) 时沿用旧密度。`Density` 对 \(z>2a\) 令宽度为一，非零且不超过 \(a\) 的旧枢轴与新密度的重叠为零，超过 \(a\) 的旧枢轴各有双份费用。\(a=0\) 时此论证仍有效。质量为一、支撑窗口及对任意满足旧密度条件的函数族的重叠上界均有单独证明。

## 外部重述和验证边界

在不修改冻结源的私有文件中，`Independent.raw_selection` 固定任意原估值环 \(O\)、当前表与稳定行，再使普通步及每个允许低位对都给出同一原前缀以上的估值环 \(B\)、两条实际 `Leading`、一个唯一新增行与相应 `Record\)。输入交换的分支显式保留顺序的两种可能。`Independent.continuation` 继续在**同一个 \(B\)** 上对其余各门取首项并扩展记录，最终表含所选和。该复核用到底层的 `Data.pairs`、`paired_up` 与 `operations`，单靠主入口的 `insert_sum` 不能读回首项证据。私有重述 SHA-256 为 `a6f73dd2affed51ffff9456647db3f4a850d029f7da69a47484af1e1808b8d0d`，严格编译和两个入口公理检查通过。

本包私有复本核对 199 个既有上游源及对象，Lean 4.37.1 单线程、信任级别零重编译和逐模块重放 20 份，检查 81 个具名证明及 209 个常量，其中证明常量 171 个。公理依赖均限于 `propext`、`Classical.choice`、`Quot.sound`。记录 SHA-256 为 `13466574f6b9875285a30f6861ceedb92597942cbde7224ce69e6a001a4f4b66`。
