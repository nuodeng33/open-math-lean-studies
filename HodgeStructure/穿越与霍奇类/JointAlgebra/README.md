# 整对应的收缩及跨维接合

Lean 4.37.1，单文件仅用 Std。分别执行

```powershell
lean --trust=0 -j1 -DwarningAsError=true Contract.lean
lean --trust=0 -j1 -DwarningAsError=true Union.lean
```

[Contract](./Contract.lean) 对应[第 189 份第三节](../KummerInput/189-two-blocks.md)。以带同一整数 U 的二块换位等式、收缩规则与自伴为输入，推出 $UNqP$ 的分解、零次比较及由底部单位群提升后的一次比较。没有在挠群中取消整数因子。

[Union](./Union.lean) 对应[第 190 份](../KummerInput/190-gluing.md)。S.dim 是约化维数，simple 允许约化部分仅一支，face 是交集的各次加厚，piece 是加厚在各分支上的逆像。ok 只看约化不可约分量上的指定值，same 是在这些分量上相同。glue 和 detect 是几何提供的一步下降。前者把各加厚上精确匹配的值从约化并提升并施加一次 P，后者使用相对 pro 核、一次群的提升及从约化底到一般底的第二次 P。由这两项和处处限制的相容关系，归纳证明了统一整数递推、每份底上的存在以及同时选择所得的相容性。

六条定理逐一打印公理。交叠的一步几何输入、Kummer 商、相对对应及完整几何定理仍为手证。另见[第 176 份的一步下降核验](../GlueAlgebra/README.md)。
