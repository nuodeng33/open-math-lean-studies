# 一次整提升同时命中指定值和可除度一

这是 [HodgeTwo 第 38 份](../HodgeTwo/38-exact-lift.md) 的整格部分。用 [Transit](../Transit/TransitQuadratic.lean) 中的整二次型、原核的模条件和有限链建立加强版。此包不形式化几何变形、对偶扭曲识别或代数实现。

## 入口

* [ExactGoal](./ExactGoal.lean) 中的 `Transit.Exact.lift_value` 给出任意整目标 $k$。若环境格含两份正交双曲平面，$d>0$，$Q(x)\equiv k\bmod d$，且存在一个向量 $y$ 使 $(x,y)$ 与 $d$ 互素，则有 $z,F$ 使
\[
          Q(x+dz)=k,\quad (x+dz,F)=1,\quad Q(F)=0 .
\]
* [ExactChain](./ExactChain.lean) 中的 `Transit.Exact.criterion` 把原扩展格含有整双曲平面与新精确条件双向联通，`Transit.Exact.from_chain` 从一条实际的 `Transit.Chain` 出发给出精确值 $d$ 和全格配对一。原来的除子方向单位配对同时保留。结论允许任意整格修正 $dz$，不宣称 $z$ 或 $F$ 属于除子子格。

先用 [ExactProbe](./ExactProbe.lean) 的四点混合差和 [ExactPatch](./ExactPatch.lean) 的余数合并找到一枚全局配对与给定模数互素的迷向向量，再用 [ExactMirror](./ExactMirror.lean) 移动第二份双曲平面。[ExactIso](./ExactIso.lean) 把配对调到模 $d$ 为一，最后由 [ExactGoal](./ExactGoal.lean) 的两次整平移取等。

## 复核

把目录放在 `Transit` 与 `Lean` 的同级，运行 `python verify.py`。可用 `--transit` 和 `--packages` 另指上游源码与固定依赖目录。脚本在独立临时目录逐次重新编译 21 份上游模块与 8 份本包模块，以 Lean 4.37.1、单线程、信任级别零及警告视作错误运行。之后检查 71 份公理声明、26 条证明引用路径，并调用 leanchecker 分模块及从空环境完整回放。路径观察器单独运行，不参与定理证明。
