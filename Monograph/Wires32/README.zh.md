# 第一章 · 五系数投影、域交换与两个 product24 实参数形式

研究版本为 [084c682fdabdd61b3dacb44b6bfecb195a22f322 的 MatrixCertificates](https://github.com/nuodeng33/open-math-lean-studies/tree/084c682fdabdd61b3dacb44b6bfecb195a22f322/MatrixFormal/MatrixCertificates)。[检查脚本](check.py) 逐个锁定 10 个历史源文件。移植保留原来的命名空间和数学结论，启用 Lean 4.37.1 的模块制，显式导入个别私有声明，并更新有限环逆元和导数矩阵的证明接口。

## 三条结论

1. [Degree32FiveCoefficients](Degree32FiveCoefficients.lean) 对任意实五元组同时给出首一中心化的 32 次实多项式、真实 B 图的 35 权重以及六门程序。五个指定行的顺序为 23、24、15、16、7，线性部分行列式为 6。其余系数并未固定。收缩模型中的判别式是平方，原图却可取到 $36+12n$ 的全部实值，取 $n=-4$ 即为 $-12$。
2. [MultiplicationFieldExchange](MultiplicationFieldExchange.lean) 令 $M=K(x,h)$，两元素各自超越，满足不可约关系 $P(x,h)=0$。对有限扩张 $L/M$，$Q=P^{[L:M]}$ 在 $K(x)$ 上关于第二元首一化后给出乘 h 的特征多项式。交换变量后的次数为 $[L:K(h)]$。代数结构的相容条件显式保留。没有假设更大扩张也由单个元素生成。应用到具体投影前还要确定生成域和不可约关系。
3. [Product24Twins](Product24Twins.lean) 构造共同中心。[Bridge](Product24TwinBridge.lean) 把实因子和共轭因子两种形式译回同一个有序电路族。[Neighborhood](Product24TwinNeighborhood.lean) 的 `both_types_neighborhood` 在整个 33 维系数空间给邻域。邻域内每个实目标都有两个不同的实因子，以及另一套共轭非实因子。后一套以实坐标描述中点和虚部，不能据此计作另一套实六门程序。两套采样矩阵在模 101 下的行列式分别为 97 和 1。

## 复验范围

在 [Legacy4371](../Legacy4371/README.zh.md) 固定核心已经核准的条件下，从仓库根执行以下命令。CORE 指向核心包的构建目录。

```sh
python3 -IB Monograph/Wires32/check.py --core-build "$CORE"
python3 -IB Monograph/Audit/recompute_wires32.py MatrixFormal
```

第一条从空包目录严格编译，检查 [868 个常量](AUDIT.json) 的依赖及 [191 条具名证明](DECLARATIONS.tsv)，并在各模块导入环境里内核重放。第二条独立复算五系数映射、共同目标、两组 33 阶采样矩阵及其双向逆。11 项重放通过，公理只用三标准公理的子集。完整记录的 SHA-256 为 `3aacf744029f200baf9d7e96523d1ce2885d0f71793a6e0d78de8ed826bcf60d`。独立[数学复核](../Audit/WIRES32_REFEREE.zh.md)和[第四关重建](../Audit/WIRES32_BLIND.zh.md)均通过。
