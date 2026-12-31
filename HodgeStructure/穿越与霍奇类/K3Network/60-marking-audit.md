# 允许的每次移动恰好增减一维，已用 Lean 回放

[第五十六份](./56-orientation-cost.md)与[第五十九份](./59-odd-descent.md)的有限二次型部分有一份独立的 Lean 核验。对分裂的二元域 $2d$ 维非退化二次空间，允许任意满足 $q(u)=1$ 的向量作一次
$$                            x\longmapsto x+b(u,x)u .
$$
把 $q=0$ 的 $d$ 维线性子空间称作极大全奇异面。固定 $A,B$ 两张这样的面。每一步都让当前面与 $B$ 的交维增一或减一，不可能相同。可取到步数
$$                              d-\dim(A\cap B),
$$
而每条从 $A$ 到 $B$ 的路，步数都等于这个数加上某个非负偶数。对于任一维数不超过 $d$ 的线性子空间 $M$，全部使其回到自己的路均长为偶数，当且仅当它是极大全奇异面。这里允许路径为空。“回到自己”只要求子空间集合相同。

## 实际定理

* [MarkingForm](./MarkingForm.lean) 从带非退化交替极化的二次式定义换位，证明自逆、保型、正交补维数及单枚反例的存在。
* [MarkingParity](./MarkingParity.lean) 的 gap 直接证明逐步交维增减，parity 给每条路的奇偶，criterion 是固定子空间的充要条件。证明无须预先假设两族的分类定理。
* [MarkingTravel](./MarkingTravel.lean) 的 toward 构造增加一维的移动，distance 给精确最小步数及全体路径的差值限制。
* [MarkingModel](./MarkingModel.lean) 在 $X=Y\oplus Y^\vee$、$Y=\mathbb F_2^d$ 上造出实际非退化型 $q(y,f)=f(y)$。quartic_mark 不需要额外输入，给出维二十时的最小保向子空间维数十、一个实现、任意两极大全奇异面的最短路和全部步数限制。第五十八份中两张四次伙伴的原始格在交格上的指数正是二的最短步数次幂。
* [MarkingAudit](./MarkingAudit.lean) 检查三十一条声明。[独立的证明项检查](./MARKING-PATHS.txt) 从 quartic_mark 追到二十八个指定引理。

## 回放范围

[干净重建及回放程序](./marking-replay.py) 使用 Lean 4.37.1，从命令行指定已有的依赖目录即可。与第三、四批的方式相同，在独立空目录以 --trust=0、-j1 和警告即错误编译五份本地模块，核对九份依赖提交、禁用项及三公理许可表。再由单独观察进程核对证明路径，重放本地模块，最后以 leanchecker --fresh 重放总审计入口。见[本次记录](./MARKING-PASS.txt)。

[第五十五份](./55-even-minimal.md)的群上同调、整格中的根提升、九环几何单值、Theta 表示、周期构造和代数对应均为数学手证或外部文献输入，不计入这次形式化。有限二元空间的取向判据不自动产生二十一槽上的代数行列式。
