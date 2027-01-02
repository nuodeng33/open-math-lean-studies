# 第 587、589、590 页张量估计的核验边界

[OuterProof](./OuterProof/OuterAudit.lean) 采用 Lean 4.37.1，单线程按 --trust=0 重编 7 模块，14 条引理及定理声明通过公理检查。读证明项的单独观察器查到预期的 11 条路径。独立 leanchecker --fresh 内核回放通过，峰值提交内存 3834 MiB。[记录](./OuterProof/AUDIT.txt) 含各源 SHA-256。

* [Outer.volume](./OuterProof/OuterVolume.lean) 对任意方形复矩阵，行有整数权 $h$，列内每行有一份模长相同、权数相反的行可替换。若对任意逐列选行（允许重复），乘积模长乘 $R^{|\sum h|}$ 皆不超过 $M$，则 $R^{\sum|h|}|\det F|\le l!\,M$。在第 587 页用 $(2,0),(1,1),(0,2)$ 的 $1,0,-1$。$M$ 来自手证的全套几何频率上界，矩阵是各槽的实向量在型别基上的坐标。
* [Outer.common](./OuterProof/OuterCombine.lean) 与 [Outer.square](./OuterProof/OuterTwin.lean) 在每批读数先按指定块分裂的情形，逐块翻转权号后再按有效批求和。对同一坐标上两个不同块权为 $+1,-1$ 且余块零者，给 $R^2$ 下界。各块共用索引集只为书写方便，可将各自索引表放进不交并，对域外位置令输入和权都为零。
* [Outer.price](./OuterProof/OuterWeight.lean) 输入按整格基表示的张量系数、变基矩阵 $B$、左逆 $A$、非负价格 $c_i$，以及 $c_i |A_{ij}|\le D$。结论将整系数绝对值乘各槽价格的总费用控制在原张量坐标模长和乘 $(|I|D)^{|J|}$ 以内。$I$ 为基下标，$J$ 为张量位置。第 589 页的 $B$ 以 $D_R v_i$ 为列，取 $c_i=\|D_R v_i\|$，手证的单位列矩阵逆界正给上述对偶估计。

本包处理有限张量与成本运算。几何格基选择、Hodge 型、积分和霍奇猜想本身均未在 Lean 中定义。按 [verify.py](./OuterProof/verify.py) 所列依赖提交准备 .lake/packages 后用 --packages 指定即可复查，观察器不被证明文件导入。
