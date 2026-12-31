# 二倍截面读数的次数代价与实际子簇延拓

全部为研究记录。一般有理霍奇猜想未解决。以下三种目标需要分开。

* **给定代表能否原样延拓。** 第 36 份给出所有正维数、所有正余维的次数平方阈值，第 37 份给出相同量级的失败例。这里是通常的光滑子簇延拓问题，阈值常数尚未优化。
* **给定全局生成商能否连同标记延拓。** 第 34 份给 $m d^2$ 下侧的正面定理，第 37 份给上侧的具体反例，厚度 $m$ 与次数 $d$ 可以独立变化。
* **换代表后能否得到目标上同调类。** 第 33、34 份有代数方向和其它方向之间的幂隙。第 35 份仅在非 Betti 有理方向证明固定厚度的行列式代价达到二次。第 37 份虽有实际延拓障碍，读数却代数。三者不能混同。

## 手证顺序

| 笔记 | 内容 |
|---|---|
| [26](./26-ordinary-small.zh.md) | 沿小参数族用普通微分同时检验预定有理霍奇目标 |
| [27](./27-fixed-support.zh.md) | 固定消去理想施加很少的条件时，以整体闭包投影杀掉读数 |
| [28](./28-partial-degrees.zh.md) | 部分次数与有界截断，得到次数 $O_N(e/d)$ 的包容簇 |
| [29](./29-surface.zh.md) | 初步的曲面估计，后文使用第 31 份的加强 |
| [30](./30-koszul.zh.md) | 低总次数的消去方程与 Koszul 迹分解 |
| [31](./31-residual.zh.md) | 由偏导导子和曲面分歧控制整份剩余除子 |
| [32](./32-actual-extension.zh.md) | 次数 $e<\varepsilon_N d^2$ 时实际延拓存在且唯一 |
| [33](./33-degree-cost.zh.md) | 用一般退化轨迹和极化插值表示任意读数 |
| [34](./34-determinant.zh.md) | 独立的 Plücker 提升给出行列式代价的更强界 |
| [35](./35-sharp-degree.zh.md) | 双射影空间的代数数方向上达到二次行列式量级 |
| [36](./36-all-dimensions.zh.md) | 去掉中间维数等式，任意正维正余维的法丛分裂定理 |
| [37](./37-sharp-extension.zh.md) | 以 $\mathbb P^1$ 上非零的乘法上同调给出实际延拓反例 |
| [38](./38-divisors.zh.md) | 对余维一，给定厚度 $m$ 的截面在 $\delta m d^2$ 以下唯一延拓，无须截面线丛全局生成 |

## Lean 4.37.1 的边界

[DegreeProof](./DegreeProof/DegreeAudit.lean) 独立核验代数和范畴部分。共 8 个模块、26 项声明、21 条证明项依赖路径，均经单线程重编译、标准三公理检查、逐模块回放及 Lean 内核的全依赖重放（--fresh）。以 [verify.py](./DegreeProof/verify.py) 从源文件在临时目录重建，参数为本地已构建依赖目录的路径，例如命令中的最后一项。见 [审计输出](./DegreeProof/AUDIT.txt)。

~~~text
python verify.py --packages path/to/.lake/packages
~~~

| 文件 | 严格核验的部分 | 仍由手证输入 |
|---|---|---|
| [DegreeSelect](./DegreeProof/DegreeSelect.lean)、[DegreeArrow](./DegreeProof/DegreeArrow.lean) | 从核到余核的非零微分选取实际增广子式，证明其一阶系数和次数界 | 局部 Artin 环中的非零微分，部分次数及沿 $Z$ 消失 |
| [DegreeResidual](./DegreeProof/DegreeResidual.lean) | 将子式信号、次数乘积和两条曲面不等式合成 $s^2<e$、次数预算与剩余交数为零 | 曲面、分歧、有效性与 Hodge 指数定理 |
| [DegreeConductor](./DegreeProof/DegreeConductor.lean) | 在高度一赋值的正规性判别和导子条件下，任意幂的整除式及 $G^3$ 消去 | $P_y$ 为导子及其覆盖剩余的几何 |
| [DegreeKoszul](./DegreeProof/DegreeKoszul.lean) | 一般幺半范畴内逐份左逆合成，迹经乘积因子化并在相应 Hom 消失时为零 | 主部与 Atiyah 迹，Koszul 三角给左逆，Serre 对偶给消失 |
| [DegreeLift](./DegreeProof/DegreeLift.lean) | 由有限代数模 $f$ 的给定满射用 Nakayama 下降，并还原二阶理想 | 正规化的截面为整且同构于 $Z$ |
| [DegreePlucker](./DegreeProof/DegreePlucker.lean) | 由一次坐标提升和二次限制单射同时唯一提升一整族二次方程 | 交型正性，线丛消失与 Grassmann 簇的 Plücker 方程 |

不存在将整个几何证明、全部有理霍奇输入或一般霍奇猜想算作已形式化的结论。
