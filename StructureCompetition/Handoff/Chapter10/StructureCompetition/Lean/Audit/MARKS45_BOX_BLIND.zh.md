# 第十章 · 双标记与正间距坐标的独立盲审

结论限定于 NIL-PHYSICAL-44.md §§1、3 的代数、实现和坐标变换步骤。核对的是双标记的实际输出、位置有序化及其常规性转移。盒内根的个数和普通多项式方向的体积分数须另用根列表和稳定性结论。

## 从原式检查

令两实位置的和为 σ、积为 π、正差为 δ。消去 π 得 π=(σ²−δ²)/4，所以判别式恰为 δ²。严格正间距恢复唯一的降序位置 (σ+δ)/2 与 (σ−δ)/2。只用非负间距会包含重根，此时不能从两点恢复每个仿射函数。代码中的 [Box](../StructureCompetition/Marks45/Box.lean) 对正间距给出双向逆映射，反向只要求判别式正，零位置没有被一并排除。

[NilChange](../StructureCompetition/Marks45/NilChange.lean) 的四个替换坐标采用幂零乘法表。核查新坐标还原旧截距的先后次序，再由 `box_pure` 与 `box_regular` 核对两个容易混淆的量。定义盒的四项等于零表的形状，而求导和计数可以在任意实际乘法表上进行。两套局部逆映射在开域内可微，所以常规性在原 39 维参数与盒坐标间等价。对 τ≠0，[BoxDerivative](../StructureCompetition/Marks45/BoxDerivative.lean) 的 `box_physical` 给出实际多项式的活跃系数，未凭连续性把 τ=0 当作普通输出。

[Programs](../StructureCompetition/Marks45/Programs.lean) 用两个不同位置上的一乘积读出，先构成五、六门，恢复同一平面后再做第七次乘法。位置交换保持终空间。外部重述直接要求从初始空间出发的七门程序，终空间还须容纳自由低阶读出。实现前提是 `Strict`，坐标互逆只需正判别式，两者在证明中分别使用。

## 独立核验范围

本人未参与本组源码的编写。依据原稿和冻结源重建问题，未用同伴的审查报告。此记录属于第四关独立盲审，未代替作者自检或第三关。

本组共 48 个目标模块，含本地依赖共 190 个。先按 LF 规范化的源文件 SHA-256 核对当前版本。原独立验证保留了该闭包中 142 个模块的成功记录，其中本组目标 0 个。逐个核对原始源码摘要、逐常量公理记录及成功重放日志。旧记录对应原平台的构建，不把新平台的二进制视为与旧对象一致。

新增复验覆盖闭包中其余 48 个模块，其中本组目标 48 个。本组新增目标使用 Windows 原生主线 chap25编译的对象，单独核对源码并在重放前后比较三个 olean 部分的散列。逐模块使用 Lean 4.37.1 官方 LeanChecker.lean 的 replayFromImports 原函数，在指定模块的小批次中串行执行，核查每一项的返回和整批退出状态。没有为这些已编译的库对象另做全量冷构建。

本组重新扫描 727 个常量，含 507 个定理条目。以 collectAxioms 和 #print axioms 对照全部条目，并按行号定位 227 个命名定理，逐条另查 227 个公开定理。所有公理集合均包含于 propext、Classical.choice、Quot.sound。独立重述的 3 条命题均在 trust=0、警告视为错误、两种隐式自动参数关闭的条件下严格编译，再独立重放。

| 私有核验清单 | SHA-256 |
| --- | --- |
| 闭包源码 | 797b0d317deb956b9b77eef6a0e778202c9b91b2041e0ee7553cb6531bc49915 |
| 本轮检查使用的闭包对象 | 027c936d4c9ab4189d188a8b914a6899493a90366525d72e29585ed0dfada7ca |
| 逐常量记录 | ec843430746e99fc50a921841bbf6f2bd6eed8e11b31a66cc4fcf93297e49fe9 |
| 增量重放凭据 | 041b316255138d79d9b7fd7d2167bb5f5cc78d57e68a0f55bc7230e92f478558 |
| 外部重述 | 0f7d4f6f65ed260f168e7d6db4c6cc21f50b0142896832e8f003c0666316a046 |

## 独立重述

~~~lean
import StructureCompetition.Marks45.BoxDerivative

namespace CrossReviewMarks
open Polynomial StructureCompetition.Marks45 StructureCompetition.PencilSelection

theorem coordinates {d : Chart} (hd : positiveGap d) (s : TableEntries) :
    0 < discriminant (decodeBox d) ∧
    encodeBox (decodeBox d) = d ∧
    plus (decodeBox d) = (d.2.2.2.1 + d.2.2.2.2) / 2 ∧
    minus (decodeBox d) = (d.2.2.2.1 - d.2.2.2.2) / 2 ∧
    boxShape 0 d = getFour d.2.1 ∧
    (Regular (boxMap s) d ↔ Regular (model s) (decodeBox d)) :=
  ⟨box_positive hd,box_encode hd,(box_positions hd).1,(box_positions hd).2,
    box_pure d,box_regular hd s⟩

theorem recovered {z : Chart} (hz : 0 < discriminant z) :
    positiveGap (encodeBox z) ∧ decodeBox (encodeBox z) = z :=
  ⟨encode_positive hz,box_decode hz⟩

theorem genuine (a b c τ : ℝ) (d : Chart) (h : Strict (decodeBox d)) :
    let t : ℝ[X] := X^4+C a*X^2+C b*X+C c
    ∃ S, Program initial 7 S ∧ ∀ e ∈ early,
      output t (C τ * X) (decodeBox d) + e ∈ S :=
  ⟨_,physical_program a b c τ h⟩
end CrossReviewMarks
#print axioms CrossReviewMarks.coordinates
#print axioms CrossReviewMarks.recovered
#print axioms CrossReviewMarks.genuine
~~~
