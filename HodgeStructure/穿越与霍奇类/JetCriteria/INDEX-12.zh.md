# 从小次数交换到任意维的泛点控制

**主要结论均为手证。**

* [135](./135-degree-three-five.zh.md) 覆盖 $p_g=q=2,\ K^2=5$ 的整个满阿尔巴内塞范围。[139](./139-degree-four-six.zh.md) 同样处理 $K^2=6$ 时所有阿尔巴内塞次数四成员。两者均给出实际代数 K3 伙伴及每张面的任意自积。次数三且典范平方六的 AC3 仍单独保留。
* [142](./142-no-new-generic.zh.md) 给任意固定的光滑连通复射影簇 $X$，每个 $n\ge3$ 造一族 $n$ 维四次覆盖 $Y$。很一般成员的所有 $X\times Y^r$ 上，有理霍奇类的函数域像均完全来自 $X$。特别地，若类在 $Y^r$ 方向只有正次数分量，就得到真闭支撑。这里允许 $X$ 维数和余维任意，例外集依赖 $X$。
* [145](./145-threefold-powers.zh.md) 在三维给出指定的光滑射影模型，所有幂的所有有理霍奇类均代数。

| 笔记 | 内容 |
|---|---|
| [132](./132-chen-incidence.zh.md) | 三次式与属一纤维化，反演保留所有全纯二形式 |
| [133](./133-sixfold-closure.zh.md) | 兼顾两种分支，六层闭包的二形式无额外符号表示 |
| [134](./134-twisted-transposition.zh.md) | 三循环转向再取新对换，构造 K3 并核对倍率 |
| [135](./135-degree-three-five.zh.md) | 用被收缩的 $(-3)$ 曲线和交型进入 Floccari 范围 |
| [136](./136-four-to-six.zh.md) | 任意维四次覆盖与六份成对选择的反号对应 |
| [137](./137-abelian-sign.zh.md) | 任意属曲线的和像上的双覆盖，反号恰为 Prym 外幂 |
| [138](./138-net-theta.zh.md) | PP4 二次式网的三次判别曲线，经平移下降到主极化 |
| [139](./139-degree-four-six.zh.md) | 以阿贝尔曲面来源的好约化覆盖全部特殊参数 |
| [140](./140-elliptic-three.zh.md) | 从椭圆底三次覆盖反向产生任意维四张表 |
| [141](./141-two-symplectic.zh.md) | 盘内链、水平绕两圈和垂直一圈，联合单值为两份独立辛群 |
| [142](./142-no-new-generic.zh.md) | 任意原簇加入这些因子后，所有正次数混合有理霍奇方向在泛点消失 |
| [143](./143-threefold-centres.zh.md) | 三维时中心恰为两点且横截 |
| [144](./144-threefold-model.zh.md) | 有限映射局部奇点与四次覆盖解消，例外不能推入中次类 |
| [145](./145-threefold-powers.zh.md) | 在完整上同调上得到实际推前满射，再到所有自积 |

“所有泛点像均来自 $X$”保留了 $X$ 自身的原问题。在任意维，泛点消失只给第一层真支撑，后续不能自动降到代数循环。

### 已核验的形式部分

[OrbitProof](./OrbitProof/AUDIT.txt) 用 Lean 4.37.1 单线程、零信任重编九模块，通过三十一条声明的标准三公理子集审计，检查十一条依赖路径、逐模块回放与 fresh 总入口回放。峰值提交内存为 3006 MiB。

* [OrbitTurn](./OrbitProof/OrbitTurn.lean) 和 [OrbitMetric](./OrbitProof/OrbitMetric.lean) 证明三循环过新对换后的非零性和精确三倍配对。[OrbitNet](./OrbitProof/OrbitNet.lean) 核对两负方向交型、行列式和 Hesse 判别恒等式。
* [OrbitTable](./OrbitProof/OrbitTable.lean) 在任意可交换加群上核验四到六及返回的整数关系。[OrbitLabel](./OrbitProof/OrbitLabel.lean) 和 [OrbitNorm](./OrbitProof/OrbitNorm.lean) 核验两种总符号下的有序选择、成员关联，以及椭圆提升和三倍映射下的匹配。
* [OrbitArc](./OrbitProof/OrbitArc.lean) 由割线与水平传输的给定置换得到交数三和六，证明具有此类端点符号的两链不能同时相似。[OrbitPencil](./OrbitProof/OrbitPencil.lean) 覆盖分歧与表示重数的数值约束、属四不稳定丛的参数上界。

没有将曲面、曲线、单值族或代数对应在 Lean 中完全形式化。
