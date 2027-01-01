# 标记配对与任意极点次数的 Lean 核验范围

[统一入口](./BerylFinal.lean) 为 KSBeryl.exclusion。执行记录见[单线程核验](./BERYL-VERIFIED.txt)，方法见[脚本](./beryl-replay.py)、[公理表](./BerylAudit.lean) 与[证明项检查](./BERYL-PATHS.txt)。输入分三支，分别对应 [302](./302-unsigned-centers.md) 至 [308](./308-arbitrary-poles.md) 的有限部分。

一、在任意有理向量空间给九十个元素，只假设任何线性关系的系数恒定。对两枚不交的二元和，各自允许正有理倍给同一元素，或同长度的两类单项置换行上同时存在全非零的负一特征向量而符号积相反。[BerylParity](./BerylParity.lean) 对每一行取乘积推出矛盾，余下情形由两枚和线性无关排掉。

二、另两支的共同 [Ledger](./BerylGrades.lean) 输入为秩分档的正整数次数、匹配数与亏秩代价，以及 $r,u,D$ 的预算。每份秩 $q$ 的匹配数 $x$ 在 $q-4$ 与 $q$ 间，代价 $e$ 至少为 $3x(x-1)/2$。如几何代价是有理数可先下取整，不损该整数下界。同秩档中的正整数次数严格递增。核验得到
$$
 \sum_q q^2 b_q\le 9r+2D+18,\qquad \sum_q b_q^2\le2u.
$$
这里 $b_q$ 是秩为 $q$ 的档数。另假设 $s\le2r-1$ 和 $(r-1)D\le 2su$。

三、[截断加权](./BerylWindow.lean)、[尺度转换](./BerylRatio.lean) 和[二次比较](./BerylSlope.lean) 控制 $r$。在 $r\ge1000$ 条件下，一支有 $\ell\ge90,\ \ell<6k,\ 2k\le\ell,\ \binom\ell k\le u\le36\ell r/5$，另一支有 $\ell\ge89,\ 2^{\ell-1}\le u\le8\ell r$。对照[组合增长](./BerylGrowth.lean) 得两支各不相容。闭合过程在入口的三个析取分支上分别给出证明项。

Lean 4.37.1，依赖锁定见脚本。八模块以 --trust=0、-j1 和警告作错误重新编译，二十七个声明的公理检查通过，仅含 propext、Classical.choice、Quot.sound 的子集。从终端到其余二十六条的实际证明项路径均找到，八模块本地内核及 leanchecker --fresh 通过。八个源文件及路径检查器的九个 SHA-256 哈希读回相符。

卷积群分类、有限单值的阶与符号来源、曲线几何、过滤的次数、与标记交叉的相容性以及对实际候选穷尽这三支的归约仍为手证。此包没有证明一般霍奇猜想，也没有给出 K3 行列式的代数循环。
