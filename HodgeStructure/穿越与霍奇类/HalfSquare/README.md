# 半个对称平方的整数计算和实现方法的分离

本目录单独验证 [54](../HodgeTwo/54-half-square.md)、[55](../HodgeTwo/55-two-halving.md)、[56](../HodgeTwo/56-universal.md)、[57](../HodgeTwo/57-eleven.md) 中的整数论证。几何输入仍是手证，尤其是使用平行移动对应搬运曲面、消去支撑上的扭曲，以及有序标量等于整商读数这三步。

## 形式化的输入和结论

[HalfModel](./HalfModel.lean) 中 L 是带整双线性配对和整半平方 Q 的阿贝尔群。扩张一枚额外负向量 $\delta$，把 $a\delta+w$ 记成有序对 $(a,w)$。`Supports L U` 是唯一的支撑假设。若 D 模二等于 $\delta$、半平方负一，V 与 D 正交，且
\[
                 8k=4a(h-a)+Q(V)(h^2-1),
                \quad h=D_1,\quad a=V_1,
\]
则 k 属于给定整数子群 U。它来自手证 54 的曲面和 56 式 (2)。代码由整向量构造满足两条格条件的 D 与 V，不假设某个所需的奇数已在 U 中。

[HalfGenerate](./HalfGenerate.lean) 的 `Supports.half` 将 $d=2k$ 和 57 式 (1) 的条件变成 $k\in U$。`Data` 将同余写成构造向量所用的整见证。`Supports.unit` 给 $d=2$ 时任意整数均属于 U。另有 [HalfExamples](./HalfExamples.lean) 的 `Supports.explicit_pair` 验证 56 中 $-21,-10$ 以及 $2(-10)-(-21)=1$。

## 终点的下界与实际取得

在 [HalfRadical](./HalfRadical.lean) 中，`Pattern` 要求另一份格 M 满足
\[
       Q_M(w)\equiv d(-x^2+xy-y^2)\bmod 2d,
\]
其中 x、y 是两枚整线性坐标，d 为非零偶数。`Pattern.barrier` 证明任意特征负根的正交格内，每一枚迷向向量与整个扩张格的全部配对都被 $2d$ 整除。[HalfGap](./HalfGap.lean) 的 `Pattern.charged` 在 $d=2$ 时去掉了正交要求。

[HalfExamples](./HalfExamples.lean) 的 `Data.enlarged` 同时比较两种实现方法。几何支撑假设只用于小格 L，对应曲面的除子格。端点下界则用于整个大格 M，对应 57 的同扭曲面代数格 P。两格只要求有保持平方和配对的映射。取 $d=2k$ 后同时证明三件事。

* $k\in U$。
* 在每个特征负根的正交格内，任一迷向向量的全部配对被 $4k$ 整除。
* 有一枚特征负根和两枚正交于它的向量，其中第一枚迷向，两者配对恰为 $4k$。

`Data.strong` 给出 $k=1$ 时的统一结论。将格上配对理想识别为终点周期、用有序单点法的损失表进行比较，以及构造满足上述条件的具体十维除子格，都还使用手证 56–57。

## 分母与核验

[HalfIndex](./HalfIndex.lean) 的 `indices` 单独核对 54 中六次与八次修正的整性。`sharp` 在给定 55 式 (3) 的提升、式 (4) 的两倍读数及相关整除假设下，证明三个分支中的精确低位。代码取 $k=1,2,4$，当 $4k\mid m$ 且 $F\bmod 4k=2k$ 时，输出读数 $\lambda\bmod 2k=k$。

运行 `python run.py` 可复核。依赖默认从相邻目录 `Lean/.lake/packages` 读取，也可指定 `--packages`。脚本核实各固定版本，将七个本地模块复制到空临时目录，以 Lean 4.37.1 单线程及信任级别零编译，检查 [49 项声明](./HalfAudit.lean) 的公理、[32 条实际证明引用路径](./ProofPaths.txt)，进行逐模块回放与空环境回放。[核验记录](./AUDIT.txt) 包含源码摘要。路径观察器独立运行，无证明模块导入。
