# 第十章 THREE-SHARED 第四关独立盲审

## 固定对象与方法

先读研究提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 下 `MultiplicationBudget/general-degree/THREE-SHARED.md` §§1、2、3、5 和 `ONE-DIRECTION-SHARED.md`，再读冻结实现。代码以 Git 树 `d7cc036eedf44239f4cb1705bd0523384383a27b` 的 `StructureCompetition/Lean` 为基准。独立校验 `chapter10c-lean.tar` 的 SHA-256 为 `070eae17578bd2cd66dc76b3c619d84b20f5f47cc09f89a338369fd81ccc013d`。归档解入新目录，预先确认不带项目编译物。只复用锁定版本的上游依赖包。Lean 4.37.1，编译器提交 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。逐份比对闭包源码、工具链声明、Lake 配置及清单与冻结树中的原始字节，全部一致。

以 `StructureCompetition.ThreeShared.Nested` 为唯一业务入口，递归解析本地导入，包括 `StructureCompetition.PencilSelection.Sixth`。独立枚举出 83 个模块，按相对路径排序的逐行清单取 SHA-256 为 `f76c380bc0aa261c0b70e0c2f138057a9b6259d90350f4464856760fc52e67bd`。行格式为文件原字节的十六进制 SHA-256、两空格、从 Lean 根目录起的斜线相对路径、LF。第二次从 Lean 的实际导入环境读取模块，集合相同。未将同章其他入口、审计辅助根或整个专著计入本次范围。

## 干净重建与公理

按依赖先序编译，每模块预检目标不存在，编译后核对源摘要。单线程使用下列命令形式，`LEAN_PATH` 为该私有目录及 `lake env printenv LEAN_PATH` 的固定依赖路径。

```bash
export LEAN_NUM_THREADS=1
lean --trust=0 -DwarningAsError=true -DautoImplicit=false \
  -DrelaxedAutoImplicit=false -Dpp.unicode.fun=true -o "$base.olean" "$base.lean"
flock "$HOME/mf25-4371/heavy-replay.lock" leanchecker -v "$module"
```

独立按源码命名空间生成 `#print axioms` 列表，以 `Nested` 导入后逐名核对。另遍历 `env.header.moduleData` 的 `constNames`，对每条本地声明运行 `Lean.collectAxioms`，包括私有和内核生成的声明。源码扫描未发现新公理、占位证明、原生判定或不安全实现。原代码中的 `Data.partial` 是一个表名，不是 `partial def`。

| 范围 | 模块 | 全部声明 | theorem 常量 | 具名公开定理或引理 |
|---|---:|---:|---:|---:|
| ThreeShared | 20 | 412 | 310 | 172 |
| PencilSelection | 34 | 860 | 506 | 318 |
| SharedReadout | 25 | 433 | 354 | 201 |
| Basic、MenuError、FiniteCover、NormRobustness | 4 | 152 | 110 | 46 |
| 总计 | 83 | 1857 | 1280 | 737 |

全部 737 项具名检查中 733 项依赖三标准公理，4 项仅依赖 `propext` 与 `Quot.sound`。1857 条声明中 1606 条依赖三项，99 条只依赖 `propext`，5 条依赖 `propext` 与 `Quot.sound`，2 条依赖 `propext` 与 `Classical.choice`，145 条不依赖公理。没有其他公理。83 次逐源编译退出码均为零，标准输出和标准错误均为空。83 次逐模块重放也全部通过。将每个成功进程的唯一输出 `replaying <模块名>` 按本次递归导入的拓扑顺序加 LF 拼接，SHA-256 为 `559ded3df2e941de45594cd85976d3cec2cbc8000606d39297fb4087106da89f`。该顺序中末四个模块为 `ThreeShared.Prescribed`、`PencilSelection.Delete`、`PencilSelection.Sixth` 与 `ThreeShared.Nested`。

## 主要数学核对

* `Program` 从 \(\langle1,X\rangle\) 开始，乘积两因子均取自先前整空间，可把结果加入线性读出。补零门消除“恰好”和“至多”的预算差。`SharedClosure` 允许选窗口和范数，但同时要求 \(d\ge2^m\) 及目标空间次数界。故所有近似空间中的每个寄存器均在同一窗口。`Vanishing` 的顺序是先选整列共同程序，对每个误差阈值，最终整单位球均受控，最后才按目标选线性读出。对任意固定 \(j\ge1\) 和范数，`CommonCosts.uniform` 给一个与预选 \(j\) 个程序无关的正间隔，允许坏目标随这组程序改变。无按所有 \(j\) 共用一个间隔的断言。
* 原文使用两条三次关系处理有限和无穷位置。实现改用齐次七次必要条件。保留 \(HL\) 交叉系数作公共未知数 \(z\)，两式为 \(m a z^2+b z+c=0\) 和 \(m a' z^2+b' z+c'=0\)。消去后
  \[
     (ab'-a'b)(bc'-b'c)-m(ac'-a'c)^2=0 .
  \]
  代入原例的方向 \(u A+v G\) 得 \(16v(u^2+v^2)^3\)。实投影唯一候选 \(v=0\)，无须判断复共同根。实际第五门使零位移**精确**为根，除掉该一次因子后，六次式收敛到 \(16(1+t^2)^3\)。七个系数各偏差不超过一时，偏差多项式绝对值至多 \(7(1+t^2)^3\)，同时覆盖所有无界实位移。无穷位置用反向参数在零点的非零常数项排除。没有假定未知乘数有界。
* `Removes.project_product` 允许第六门两个因子都含第五次新增方向。删去第五空间平方中对应的六个高列后，第六门可投影为旧乘积加第五线性方向及旧空间。与前述第二条真实乘积线排除相接。这里的投影仅用于证明，不给真实程序额外的可用读出。
* 另用有理数多项式直接展开和按最高项消元，复得 \(E^2,U^2,V^2,(V+\langle A\rangle)^2\) 秩依次 \(8,12,17,23\)。后者新增次数 \(25,26,28,32,36,48\)。\(P_9-A^2\) 为次数 46、首系数一，\(P_7-AR-A/4\) 为次数 22、首系数 \(1/4\) 且次数 21 系数为零。故 32 与 48 的消元不会混入低次平方空间。对 \(Y,N,Z\) 的前六项也复得 \((1,0,4,0,6,4),(1,0,5,0,10,5),(1,0,3,0,3,3)\)。
* 嵌套例的逐目标上界用独立的 Horner 实现。计算 \(G\) 的两个真实乘积 \(B_1,B_2\) 满足 \(G=B_1+B_2-T\)，\(A=T(T-(R+X)/8)+(B_2-X^2)/4\)。逐项展开验证这两式后，末门 \(T(q+a(T-(R+X)/8))\) 可同时加入 \(Tq\) 和 \(aA\) 的主要部分。剩余都是旧读出，因而不需对一般次数的混合 Horner 定理作额外假设。

## 结论范围

`finite_flag` 给原例 \(W,K,J\) 的两个共享成本分别为 \(7,8,9\)，以及低一预算的每个固定有限菜单的正误差。`nested` 和 `strict_error` 对每个 \(m\ge6\) 给空间维数 \(m+2\)、逐目标实际 \(m\) 门可行、两个共享成本 \(m+1\) 和任意固定有限菜单的严格间隔。前者的固定旗与后者的延拓空间自下一层起不同。该闭包还给 \(W\) 的逐目标实际实现及 \(Z\) 的六门读出。没有由这些入口推出 \(K,J\) 全部高次成员的逐目标闭包内部性、三张三十二次图的内部性、受限双输出距离或 §4 的扰动正规性。对于原文提到的一般一方向家族，本次审查只确认用于此特定旗的排除路线。
