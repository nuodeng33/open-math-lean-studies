# MF-25 研究断点　2026-12-16

本分支继续处理 \(d(6)\) 的 30 与 32 两种可能。
完整的共同实缺口还没有找到，也没有证明三图联合稠密。
本轮成果为经典证明和精确运算。未把整条依赖链形式化为 Lean。

## 2026-12-20　最高三项余式同时任意

[三项覆盖](../DIRECT-MF-19/TRIPLE.md) 给出
\(X^{32}+\tau X^{15}+I X^{14}+J X^{13}\) 对一切实系数的 A 图六乘逼近。
设 \(N=\max(|\tau|^{1/17},|I|^{1/18},|J|^{1/19})>0\)。
在平方根坐标中其余各项满足
\(|S_i|\le2^{-52}N^{16-i},\ |R_j|\le2^{-52}N^{32-j}\)
时整个目标属于 A 实闭包内点。特别对任意其余 24 槽紧集，
三个最高余式足够远时全部被覆盖。允许十五次项独自主导。
五个面的 181 盒通过，包含 24 项同时扰动。重放 `triple_identity.py`、
`triple.py 0`、`triple.py -1 1` 与 `triple.py -2 2`，见文末。
证明使用 Brouwer 和允许守卫退化的真实逼近，未证每点有精确门。
未由此判定低槽与这三项一般竞争时的稠密性，未增加 Lean 形式化。

## 2026-12-20　直接覆盖十五次余式零面和两侧区域

[整张零面](../DIRECT-MF-19/README.md) 和 [两槽的所有比例](../DIRECT-MF-19/TWO.md)
给出 A 图的直接覆盖。写 \(Y=S^2+R\)，S 是无穷远形式平方根的多项式部分。
任意 \(R_{15}=0\) 的目标均在完整实像闭包中。若 \(R_{14},R_{13}\) 至少一个非零，
则该点是内点，在其邻域内 \(R_{15}\ne0\) 的目标有有序正则真逆。
同一证明覆盖其余参数紧而这两项联合趋于无穷的全部方向。
本轮重放 `check.py`、`identity.py`、`verify_arc.py`。未排除其余区域。

[有理数六乘构造](../DIRECT-MF-19/CIRCUIT.md) 对整张零面给出具体算法。
对有理输入，若各分子分母至多 B 位，所需系数误差为 \(2^{-l}\)，
六个乘法门使用的各标量至多 \(O(B+l)\) 位，生成所需位运算为多项式量级。
在原坐标精确保持首项。`circuit.py` 生成，`replay.py` 仅用标准库独立回放。
实测包括正、负、零三种 \(R_{14}\)，以及 \(R_{14}=R_{13}=0\)。
未据此声称浮点稳定性或零面上逐点都有精确六乘电路。

## 2026-12-19　三图的低次数正定矩阵检验

[GRAM](GRAM.md) 把共同开缺口等价地写为同一有理目标上的三份正定矩阵恒等式。
在三张与原源多项式同构的图中，平方前的普通总次数上界分别为 20、22、24。
限制到任意非空简单逆子集，允许单项式的评价秩严格超过该子集大小的一半。
这一步排除了只在少数非实共轭对上支撑的伪正泛函。
未限制目标系数次数，矩阵仍可能很大，尚未找到联合缺口或证明全覆盖。
本轮 `python -B gram.py` 已逐项代回三张原图并核验 255 个小模型子集。
C 图半差的常数项为 qD(0)，须计入单独的二次方程。

[HEIGHT](HEIGHT.md) 进一步给出矩阵系数的目标加权次数上界，
并核验证书中可同时使用的两种次数限制。运行 `python -B height.py`。
这使系数比较成为有明确上界的有限问题。直接展开最坏情形仍然过大。

## 先看完整三图

1. [联合单值群](README.md)（`d6841bc`）处理原先 27 个系数
   全部给定的情形。次数记作 \(2a,b,2c\)，A、C 各保留半差两号。
   通过普通折的局部交换、目标偏导的无极点性和正权归纳，
   三图的一般复单值群是 \(W_a\times S_b\times W_c\)。
   任一给定非恒定多项式路径的一般平移仍有逐图传递性。
   第一图奇换号是否保留，由八维空间 \(V_0\) 精确区分。
   这不说明具体实室的复共轭有无不动点。
2. [共同缺口](GAP.md)（`cba80008a41d759b39d10f168ba2358c401a19e1`）
   给出同一目标上三图同时无实逆的带号和。
   其本原多项式绝对不可约，规范后首项是八次幂、常数项是平方。
   任一有理点的严格负值，或任一光滑实零点，都足以证明存在共同开缺口。
   反方向可在 §4 的二次方程代数中证明 \(-1\) 为平方和。
   §5 排除了全部仿射一次平方项的方案。没有生成指数次数的整式。
3. [四次检验](QUARTIC.md)直接用原图关系。四次式取到零或在有理点小于 1 就给共同开缺口，普遍下界 1 给联合稠密。它的变量数可能很大，尚未得出哪种情况成立。
4. 如果改走边界路线，使用 [J44AE](../J44AE/README.md) 的六个来源。
   [SIX-GLOBAL](../SIX-GLOBAL-15/README.md) 指出的相对同调变化
   必须来自多标记共同作用。单个局部解或某张图的有向数为零都不判定原题。

5. [正泛函的最低选取次数](SELECTOR.md)在三图均有实逆的一块开集上，
   证明归一化正泛函的最低代数选取次数恰为 \(\min(a,b,c)\)。
   允许在三图间混合、从可数份有理公式中选取仍不能做到有理覆盖。
   这限制了证明方法，不决定联合稠密性。

## 再看 B 图的实提升

* [精确次数](../ODD-PROJECTION-15/THREE-INFINITY.md)（`5e44389`）
  是固定三个源参数 \((A,d,q)\)，配 24 个实际槽的 1155 次投影。
  仿射交数 \(10359-4932-4272=1155\)。这不是完整 B 图的次数。
* [有限平坦性](../ODD-PROJECTION-15/PROPER.md)（`ffb64d1`）与
  [真门守卫](../ODD-PROJECTION-15/GUARD.md)（`5c3cd74`）
  给一般高部上全部九个低标签的一致结果。大 q 的两侧都有真门。
* [最后三项](../ODD-PROJECTION-15/JOINT.md)（`339ecdd`）
  对 \(Y_6,Y_{10},Y_{12}\) 的同源检验给 175 个十八次生成元。
  若用平方和方程，关于这三项的最低次数为 36。旗变量次数另计。
  没有证明任意一般实靶都存在合格的旗。下一步应针对同一目标证明
  实零点存在，或在一般开部给出三图同时无逆证书。

## 复算

Python 3.12.16、SymPy 1.14.0、python-flint 0.9.0。
完整图的跨核检查需要固定上游
[ebd7f530 的 degree32](https://github.com/nuodeng33/open-math-lean-studies/tree/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32)，将 synthesis 与
a_exchange/boundary_chart 加入 PYTHONPATH，保留断言。
从本目录运行下列命令。本轮均实际运行成功。

~~~sh
python -B check.py --cross
python -IB gap.py
python -IB quartic.py
python -B ../J44AB/verify-critical-walls.py --cross
python -B ../J44AC/verify-polar-separation.py --cross
python -B ../J44AK/verify-joint-scalar.py --cross
python -B ../J15/verify-j15-all-axes.py --cross
~~~

投影命令从 `../ODD-PROJECTION-15` 运行。

~~~sh
python -B four.py
python -B three_cert.py
python -B three_bound.py
python -B three_finite.py --exact
python -B three_vertical.py
python -B three_infinity.py --vertices
python -B unbounded.py
python -B finite_lift.py
python -B guard.py
python -B joint.py
python -B joint_jets.py
~~~

有限域秩、模素数因子次数、方向导数、局部幂级数消项和区间证书
各有专门用途。`gap.py` 的四组小例只核公式。
上游赋值分类按固定证明引用，没有重新穷举。没有进行论文或版本发布。
