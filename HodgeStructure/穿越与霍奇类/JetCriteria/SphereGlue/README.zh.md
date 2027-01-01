# 一组全局二次方程精确合并有限多个闭子概形

对应 [球面上的霍奇类（十一）](../sphere-XI.zh.md) 第二、三节的交换环部分。主入口是 [SphereGlueMain.lean](./SphereGlueMain.lean) 中的 `SphereGlue.universal`，另有保留指定方程表的 `SphereGlue.fixed_table`。

任意含幺交换环 $R$，任意有限位置集 $I$ 和有限方程集 $K$。每份给一列 $f_i:K\to R$，其分量理想 $J_i=(f_i)$ 彼此互素。通用定理从这些输入直接给一列 $F:K\to R$，同余 $F\equiv f_i\bmod J_i^2$ 同时对全部 $i$ 成立。然后对任意 $w_i\in R$ 满足 $w_i(1-w_i)\in J_i$，给出 $z\in R,y:K\to R$，满足
$$
  \sum_{k\in K} F_k y_k=z(1-z),\qquad
             z-w_i\in J_i\quad(\forall i),\qquad
    (F,1-z)=\bigcap_i (f_i,1-w_i).
$$
这里严格比较理想，因而保留所有幂零信息。若已给 $F$ 满足前述二次同余，则另一入口证明同样结论，不重新选取 $F$。

* [Square](./SphereGlueSquare.lean) 用中国剩余定理取 $F$，从平方理想中的成员写出系数在 $J_i$ 的一次组合。
* [Matrix](./SphereGlueMatrix.lean) 由上述表达造 $M_i\equiv1\bmod J_i$ 使 $F=M_i f_i$，伴随矩阵直接证明 $b_i=\det M_i$ 满足 $b_iJ_i\subset(F)$。
* [Residue](./SphereGlueResidue.lean) 用每一对互素性证明 $b_i\in J_j$（$j\ne i$），令 $z=\sum b_iw_i$，得到 $zx\in(F)$ 与逐个 $w_i x\in J_i$ 的等价。
* [Base](./SphereGlueBase.lean) 将该等价改写成标记理想，主入口回收二次方程的真实系数。

这里没有形式化预备的局部厚度、坐标次数、仿射丛上的几何实现、Hurewicz 或霍奇猜想。次数上界要用正文中另外构造的受控 $F$，再代入固定表版本。中国剩余定理本身不提供该次数上界。

## 核验

使用 Lean 4.37.1 与 [verify.py](./verify.py) 指定的依赖提交。在本目录运行

    python verify.py --packages <path-to-.lake/packages>

脚本核对各依赖版本，逐项以 `--trust=0 -j1 -DwarningAsError=true` 在空临时目录重建。六个模块，17 个声明（15 条定理），公理只允许 propext、Classical.choice、Quot.sound。另核验最终定理到其它 16 个声明的实际证明项依赖链，并逐模块回放及执行 `leanchecker --fresh SphereGlueAudit`，记录见 [AUDIT.txt](./AUDIT.txt)。
