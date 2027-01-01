# TwiceRootProof 核验边界

对应[第 528 页](./528-real-rank.zh.md)第一节与[第 533 页](./533-real-exact.zh.md)中两张局部支相加后的线性代数。Lean 4.37.1，数学库提交 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf。五份本地模块在独立临时目录按 --trust=0、-j1、-DwarningAsError=true 从源文件编译。十个定理检查公理依赖，仅允许 propext、Classical.choice、Quot.sound。核查主入口至其余九个定理的实际证明项路径，逐模块及 leanchecker --fresh TwiceRootAudit 回放通过。[日志](./TwiceRootProof/AUDIT.txt) 的 SHA-256 为 3f2cf5d220415ced835f840321615bc63b42f206d123bad9b5eeba31ee57443b。

## 两条几何输入

令 $F$ 为记录 $k$ 个方向的系数空间，$V$ 为反号上同调，$X$ 为实底的目标次数，$i:F\to X$ 单。取 $H^1(E)$ 的一个基 $e,Je$ 使规定的非零泛函在这两枚上分别为一、零。这样的有理基存在，因 $J^2=-1$。用这份基将椭圆一次的 $k$ 份直和写成 $F\times F$，记各枚椭圆箭头之和为 $s:F\times F\to V$，截面限制为 $p:V\to X$。每枚几何输入的非零倍率可先计入 $i$。

* [TwiceRootCore](./TwiceRootProof/TwiceRootCore.lean) 的 Reads 取 $p s(x,y)=i x$，并要求 $s(x,y)=0$ 时 $s(-y,x)=0$。后者在第 528 页来自核是子霍奇结构，$J$ 在两个复型上各为固定标量，故 $J$ 保整个核。该旋转条件并未预设 $s$ 为单射。TwiceRoot.twice 推出 $2\dim F\le\dim V$。
* [TwiceRootPair](./TwiceRootProof/TwiceRootPair.lean) 的 Branches 改读数为两张支的和 $i x+(-1)^q i((-1)^q x)$。两个号来自第 533 页的实法向及周期共轭。combine 证明此值为 $2i x$。在 $2\ne0$ 时仍满足前述单射及核条件，读数像不因乘二改变。
* [TwiceRootExact](./TwiceRootProof/TwiceRootExact.lean) 从维数上界恢复双射、完整像及看不见的方向。[TwiceRoot.exact_read](./TwiceRootProof/TwiceRootMain.lean) 合并两支与上界，得精确维数、双射、$p$ 的像等于 $i$ 的像，并且 $\ker p$ 精确参数化为唯一的 $s(0,y)$。

第 532 页的紧支撑推前、弱 Lefschetz 上界、光滑或代数几何构造、实际图及霍奇结构均是手证输入，本包不曾形式化这些部分。重放时在 [TwiceRootProof](./TwiceRootProof/verify.py) 目录运行 python verify.py --packages 并给出所需 .lake/packages 路径；需要已固定版本且构建完的依赖。
