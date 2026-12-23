# 策略费用切换能否证明内在竞态

第七章在表示不变性定理之后使用下例。第十章在共享读出障碍之后，用同一模型比较固定程序、固定分量和按间隙自适应的选择。原始证明保存在 [MF‑01 独立分支的固定提交](https://github.com/nuodeng33/open-math-lean-studies/tree/eccec03246546d55c8436fe3e242baeed9691443/SignCompetition)。

## 第七章的反例

零次乘法时，全部程序就是仿射函数。原始权重空间只有一个稳健分量。保持每组原始权重都可表示，将斜率改由下式给出。

$$
q(b,t)=(b,4/3+\max(t-1,0)+\min(t+1,0)).
$$

这是连续半代数的适当满射，每条纤维都连通。平坦段把开集压到线上，因而缺少开放性。上层恰有两个稳健分量。允许在给定分量内按间隙重新选择权重后，绝对误差的下确界为

| 参数范围 | $\delta=1/4$ | $\delta=3/4$ |
|---|---:|---:|
| $t<-1$ | $2/3$ | $1/7$ |
| $t>1$ | $3/5$ | $1/3$ |
| 全部权重 | $3/5$ | $1/7$ |

两个间隙下领先的分量不同，但右侧分量的两点最坏值已等于全模型的 $3/5$。这个例子说明在原始权重不变的情况下，表示的局部开放性如何改变分量及其逐点比较。参见 [Zero.artificial_exact 与 artificial_no_common_optimum](https://github.com/nuodeng33/open-math-lean-studies/blob/eccec03246546d55c8436fe3e242baeed9691443/SignCompetition/Lean/SignCompetition/Artificial.lean)。

## 第十章的量词

符号函数逼近使用项目原绝对误差。对任意非空 $D\subset(0,1)$，令 $a=\inf D$，$E_m(a)$ 为固定预算 $m$ 的最优误差下确界，约定 $E_m(0)=1$。在全部实权重上，[original_minimax](https://github.com/nuodeng33/open-math-lean-studies/blob/eccec03246546d55c8436fe3e242baeed9691443/SignCompetition/Lean/SignCompetition/Gaps.lean) 给出

$$
  \inf_\theta\sup_{\delta\in D}\mathcal E_\delta(p_\theta)
  =\sup_{\delta\in D}\inf_\theta\mathcal E_\delta(p_\theta)
  =E_m(a).
$$

三个更具体的结论分别使用以下量词。

1. [three_winners 和 winner_costs](https://github.com/nuodeng33/open-math-lean-studies/blob/eccec03246546d55c8436fe3e242baeed9691443/SignCompetition/Lean/SignCompetition/Switching.lean) 比较三条给定构造的准备费用上界。在 $1/2,2^{-512},2^{-2^{100}}$ 上分别由 Direct、Chebyshev、Lag 领先，费用依次为 $6,650,2^{100}+3260$。全模型最小门数不能从这个表读出。
2. [Routes.one_branch](https://github.com/nuodeng33/open-math-lean-studies/blob/eccec03246546d55c8436fe3e242baeed9691443/SignCompetition/Lean/SignCompetition/RouteSelection.lean) 先固定 $M,k$ 且 $M\ge6+8k$。对每个符合 `Presents id q` 的表示，可预先选定同一上层稳健分量、一个程序和严格低于目标精度的统一误差界，覆盖三条构造在该预算和尾段长度下能认证的间隙的并集。三处示例同时适用的充分预算是 $M\ge2^{100}+3260+8k$。尾段长度另随间隙调整时，程序也可随之改变。
3. [Four.robust_all_gaps](https://github.com/nuodeng33/open-math-lean-studies/blob/eccec03246546d55c8436fe3e242baeed9691443/SignCompetition/Lean/SignCompetition/Bridge.lean) 固定四门和一个分量，允许在分量内逐点逼近下确界。该稳健分量位于通用表示上，进一步改变表示时要求连续、开放、满射和连通纤维。四门低于上项的准备预算。

[任意预算的逐分量论证](https://github.com/nuodeng33/open-math-lean-studies/blob/eccec03246546d55c8436fe3e242baeed9691443/SignCompetition/GENERAL.md) 涉及原始权重空间每个分量，目前保留为数学证明。未据此登记一般预算的 Lean 定理，也未推出连续选取逐点最优权重。

## 复核与复现

在含上述对象和上游提交 `33b417a6821d34a284b3c8b116e5612eaff7d356` 的仓库根目录运行 `python -IB Monograph/Audit/MF01/check.py HEAD`。脚本读取 Git 对象，核对 69 个实际导入的 P0/P1 源与专著中对应文件逐字节相同、原始 SignBudget 树不变、工具链与依赖版本、两组输入摘要、174 项公理打印、32 条证明依赖及重放日志摘要。

[独立包的原始验收记录](https://github.com/nuodeng33/open-math-lean-studies/blob/eccec03246546d55c8436fe3e242baeed9691443/SignCompetition/REVIEW.md) 覆盖 31 个桥接模块、102 个 MF‑01 模块与 69 个共享模块。要重新编译与重放，在固定提交的独立工作树内进入 `SignCompetition/Lean` 运行 `python3 -u verify.py`。专著的离线核对只验证输入与记录的一致性，主工程的模块数不重复计入这些依赖。
