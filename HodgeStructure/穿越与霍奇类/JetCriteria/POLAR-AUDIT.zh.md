# 第 569–572 页的四个线性计算

[PolarProof](./PolarProof/) 用 Lean 4.37.1 只检查以下代数语义。尚未把微分几何、Grassmannian、向量丛、测度紧性或第 573 页的几何等价写入 Lean。

* [defect](./PolarProof/PolarLeft.lean) 在三份模及左逆 $LP=1$ 下，从 $-BL$ 与 $P$ 的复合得到 $B$ 的完全抵消，用于第 569 页的 $(0,1)$ 项。代入 $P=\delta\beta''$，$\delta$ 放在左边或右边相同。剩余两项的范数及导数阶均为手证。
* [isolate](./PolarProof/PolarSigns.lean) 对任意交换环和前面任意有限列，令末个符号补足全部符号的积为正。递归枚举前面的全部正负，证明所得和除去常数正是 $2^{j-1}$ 倍全积。几何使用偶次形式的交换环，每枚可分解二形式的平方为零，所以单线的指数为一加该形式。
* [visible](./PolarProof/PolarRank.lean) 若第 571 页全部二项测量张量为零，且第一份切映射有一枚不为零的二阶子式，则另一份切映射全零。形式化证明直接用子式消去，允许第一份仅有一对独立行。有限批内积的选择及其范数界仍按正文手证。
* [compress](./PolarProof/PolarCompress.lean) 给第 572 页同一个变分的有限差分证明。记 $d_{ij}$ 为第 $i$ 份压缩矩阵的第 $j$ 个对角元减原均值，$u_{ij}$ 为该行非对角模平方和，$c_i=u^\dagger A_i u$ 减原均值。极小性要求把第 $j$ 方向按参数 $t\in(0,1]$ 与外部单位向量混合后能量不降。新对角按原均值中心化只可能比按新均值中心化的能量更大，所以必有
$$
    0\le \sum_i \{(d_{ij}+t(c_i-d_{ij}))^2-d_{ij}^2-2t u_{ij}\}.
$$
最后一项来自非对角第 $j$ 行和第 $j$ 列同时缩放。Lean 从这些不等式、非对角代价非负及各表中心和为零出发，代入适当正有理式参数，推出每项 $d_{ij}=u_{ij}=0$。不依赖求导或极限。紧性和外部单位向量的选择仍在手证内。

已用单线程、--trust=0 及 -DwarningAsError=true 复编 6 个本地模块。10 份声明的公理检查、6 条证明项路径、逐模块回放及 leanchecker --fresh PolarAudit 均通过。公理至多为 propext、Classical.choice、Quot.sound。峰值提交量 3199 MiB。[核验记录](./PolarProof/AUDIT.txt) 的 SHA-256 为 547dd27c0afef8a66e24a738f0b74878dbcbbb1d4bf4c05b774047fb4bb37101。
