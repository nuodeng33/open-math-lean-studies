# OrbitRankProof 核验边界

对应 [第 500 份](./500-ellipse-edge.zh.md) 的有限轨道消项。使用 Lean 4.37.1，数学库提交 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf。五份模块在独立临时目录按 --trust=0、-j1、-DwarningAsError=true 从源文件编译，十三条定理均检查公理依赖，允许的只有 propext、Classical.choice、Quot.sound。十二条从最终入口到其余各定理的证明项依赖路径逐条复核，五份本地模块回放及 leanchecker --fresh OrbitRankAudit 均通过。日志见 [AUDIT.txt](./OrbitRankProof/AUDIT.txt)。

## 证明入口

* [OrbitRankRoots](./OrbitRankProof/OrbitRankRoots.lean) 对任意交换环的多项式 $C_i(t)$ 建立二次取系数后的置换不变与增广为零。这里二次指逐变量取两次系数，不限二次式。
* [OrbitRankPower](./OrbitRankProof/OrbitRankPower.lean) 把特征根方程送到不变正次生成的理想商，推出每个 $C_i(t)^d=0$，并在小于 $d$ 的幂上按次数消去。
* [OrbitRankTransfer](./OrbitRankProof/OrbitRankTransfer.lean) 从对各生成元的消项，经理想归纳推广到全部乘积，得到谱秩下界。
* [OrbitRankTop](./OrbitRankProof/OrbitRankTop.lean) 的 OrbitRank.edge 在 $m=(d-1)q$ 确认只有最高系数之 $(d-1)$ 次幂留下。OrbitRank.spectrum 合并秩下界和取等时该项非零的必要性。

题中 $m=r-1$，$q$ 为谱模秩，$d$ 为排列中所有位置数，包含相撞后仍保留的重复位置。代入 $C_i=c_t(W_i)-1$，$w_k=(-1)^{m+k-2}/((m-1)!k)$（$k>0$），$w_0=0$。形式化采用更宽的任意 $w_k$，并将正次不变乘积的消失作为加法读数的输入。覆盖的上同调下降、代数循环构造、奇次陈特征与对数系数的几何识别、三点充分性和具体薄环的二点排除均非本包已形式化内容。

## 重放

在含固定依赖和已构建库的环境，从 [OrbitRankProof](./OrbitRankProof/verify.py) 运行 python verify.py --packages 指向对应的 .lake/packages 路径。验证程序先检查依赖及工具链版本，再在独立临时目录编译和回放。本次日志的 SHA-256 为 3358c133768067cd5a1dc631fa5cb80a2f96de4f7f7641a862e6ccc700ddf3cd。
