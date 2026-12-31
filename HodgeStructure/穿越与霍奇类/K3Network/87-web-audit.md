# 正交标架局部计算的 Lean 核验边界

[第八十至八十三份](./80-repeated-zeros.md)的以下代数步骤已单独核验。记录见 [WEB-PASS.txt](./WEB-PASS.txt)。Lean 4.37.1，按锁定版本从空临时目录重编本组四个模块，选项 `--trust=0 -j1 -DwarningAsError=true`。二十三条声明均只用标准三公理的子集。检查两个终点到各辅助定理的二十二条证明项路径，逐模块重放及 `leanchecker --fresh WebAudit` 通过。可用 [web-replay.py](./web-replay.py) 加 `--packages <相应的 .lake/packages>` 重建。依赖表与工具版本见脚本和日志。

* [WebPencil](./WebPencil.lean) 在任意域上取两行表，假设各列非零且任意两枚不同列不成比例。把每列按独立速度乘标量。这正是第八十二份主部坐标的线性模型。形式化内容包括微分单射、每槽的接触配对为零、二阶子式恰为对应两速度之积乘非零常数、非零秩一当且仅当速度支撑恰为一槽，以及秩一像在该槽取尽所有值。
* [WebResidue](./WebResidue.lean) 取两项局部坐标。极点处验证 $F\det(\alpha,d\beta(n))=1$ 且 $d\beta(T)=b\alpha$ 给 $J_\beta=-b$。简单零点处把两列取为 $u+h\beta,r\beta$，输入 $F\det(u,\beta)=A^2$ 和相应非零条件，推出 Jacobian 与 $h$ 无关，$FJ=A^2r$，迹能唯一调到指定值。给定平方根 $\tau^2=J$，验证调整到 $2\tau$ 后的特征值条件，以及主部坐标 $Atx/\tau$ 的配对精确为 $Fxy$。形式语言没有从任意域推断所有所需平方根存在。
* [WebFrame](./WebFrame.lean) 的主定理 `KSWeb.Data.frame` 合并以上简单点与切向结论。给定 $w_i^2=F_i$ 且 $w_i\ne0$，每条非零秩一像线实际取到一枚单位向量，单独反转该处 $\tau_i$ 就把这枚向量反号。极点处的 `KSWeb.at_pole` 是另一个入口。
* [WebAudit](./WebAudit.lean) 和只读的 [WEB-PATHS.txt](./WEB-PATHS.txt) 分别检查公理与证明项路径。

导数公式何以来自曲线上的线丛、主部坐标怎样由留数得到、法向修正的插值同时可行性、四十五张八次曲线的交数、二十四次读数和第二十五次读数的区别仍是几何手证。此包没有把 Hodge 类或整个几何输入形式化。
