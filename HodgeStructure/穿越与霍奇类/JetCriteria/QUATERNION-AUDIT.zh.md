# 多点分块与四元数重数空间的 Lean 核验边界

两份包分别为 QCoverProof 和 QCrossProof。第一份独立于 QuadForce，第二份把第一份的具体四槽输入送入主线的抽象四槽定理。所有几何输入仍按相关手证核对。

## 一　单独的 QCoverProof

* QCoverCut、QCoverPartition 对任意有限分块证明 [292](./292-many-incidence.zh.md)、[304](./304-joint-images.zh.md) 的同调维数门槛。每块上界不超过其每个槽的正维数，且总同调次数不超过预期最高次数时，或者有单槽，或者每块恰为二槽且精确满维。奇数总槽数一定有单槽。
* QCoverData 在任意特征零域给出两枚反对易且平方均为负恒等的算子及所需标量 $z^2=-1$。对 $i$ 的 $z$ 特征空间 $M$，直接构造线性同构 $(x,y)\mapsto x+jy$，其逆为 $(p(v),-p(jv))$，其中 $p=(1-zi)/2$。未从外部假设重数空间分裂。
* QCoverForm 在 $M$ 上构造 $b(x,y)=B(jx,y)$，由原对称非退化交型 $B$ 及 $i,j$ 等距性证明它交替、非退化，并由给定的对易单值等距作用诱导保型的重数作用。
* QCoverMatrix 证明任意四个标量指定的 $2\times2$ 矩阵在这两份 $M$ 上的作用，确为 $1,i,j,ij$ 的一份线性组合。
* QCoverGrid、QCoverPull 和 QCoverOutput 以 [301](./301-quaternion-incidence.zh.md) 的几何结论作为输入。每份全空间不变四线性式属于三种成对图读数的张成，每条边允许四个标号。把任意重数空间不变四线性式沿 $p$ 的四次外积拉回，再对整个张成空间作归纳，证明该式在 $M$ 上只剩 $b$ 的三种标准配对。为此才可使用抽象四点定理。

在 QCoverProof 目录运行

```sh
python verify.py --packages /path/to/project/.lake/packages
```

[AUDIT.txt](./QCoverProof/AUDIT.txt) 记录 9 个本地模块，26 条定理公理清单，24 项证明依赖路径。复核文件 SHA-256 为 `94da21d744229934e77e0e6c0b098aa6ac30a7423c184563a2736dccab015ee7`。

## 二　按源文件核对 QCrossProof

接合文件 [QCoverToQuad.lean](./QCrossProof/QCoverToQuad.lean) 直接构造 QuadForce.Form。入口 QCover.Data.full 给出限制到 $M$ 的单值像无限、交换子标量、指定无穷小空间恰为全辛李代数。它保留主线前提，即四点几何张成、给定的非退化对称型与四元数作用、单值半单性在所需空间上的分裂、若单值有限则可区分不同型的固定部分命题，以及代数群李代数为零蕴含有限像等条件。

在 QCrossProof 目录运行

```sh
python verify.py --packages /path/to/project/.lake/packages --cover ../QCoverProof --quad /path/to/QuadForce-source
```

外部目录只读以下源文件，均按 SHA-256 逐个锁定。第三方库的提交与本地模块列表见 [verify.py](./QCrossProof/verify.py)。不读取这两份外部目录的任何预编译模块。

* `--cover` 指向含 `QCoverData.lean`、`QCoverForm.lean`、`QCoverMatrix.lean`、`QCoverGrid.lean`、`QCoverPull.lean`、`QCoverOutput.lean` 的目录。
* `--quad` 指向含 `QuadForceForm.lean`、`QuadForcePair.lean`、`QuadForceOperator.lean`、`QuadForceEquivariant.lean`、`QuadForceTest.lean`、`QuadForceValues.lean`、`QuadForceScalar.lean`、`QuadForceFrame.lean`、`QuadForceSpan.lean`、`QuadForceApply.lean`、`QuadForceInvariant.lean`、`QuadForceTrace.lean`、`QuadForceContract.lean`、`QuadForceBilinear.lean`、`QuadForceTwo.lean`、`QuadForceIrreducible.lean`、`QuadForceMain.lean` 的目录。

[AUDIT.txt](./QCrossProof/AUDIT.txt) 记录共 25 个模块、4 份入口的公理清单及 8 条到两侧定理的依赖路径。复核文件 SHA-256 为 `e436d2af6c29e5f9a9921c79e7f2e0eda865f3d0d93d20db414635adfa2b618d`。

## 三　核验口径

两包均按 Lean 4.37.1、单线程、`--trust=0` 及警告作错重编。检查的入口只依赖 propext、Classical.choice、Quot.sound 范围内的公理。另经 leanchecker 常规逐模块回放和审计模块的 `--fresh` 内核重放，检查编译产物哈希不变。各次运行峰值提交量均为 3677 MiB。路径观察器另行读取证明项，不进入所核定理。

没有在 Lean 内构造混合霍奇结构、射影解消、拓扑单值、极化或 Chow 类，也没有将 [302](./302-quaternion-powers.zh.md) 的完整几何结论写成这些核验中的无条件结论。
