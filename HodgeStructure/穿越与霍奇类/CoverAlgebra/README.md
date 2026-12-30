# 有限覆盖的相容性与判别式群的整数界

在本目录用 Lean 4.37.1 运行

```powershell
lean --trust=0 -j1 -DwarningAsError=true Closed.lean
lean --trust=0 -j1 -DwarningAsError=true Transfer.lean
```

[Closed](./Closed.lean) 是[第 194 份](../KummerInput/194-cross.md)第四节的抽象证明。允许每张底有多种含冗余的有限覆盖。给定每个覆盖上的存在及固定投影后的独立性，取两份覆盖的共同细化，证明全部闭子底间可以同时相容选择且结果唯一。P 在此指该篇公式 (3) 的整体算子，包含全部倍数。

[Transfer](./Transfer.lean) 是[第 196 份](../KummerInput/196-transfer.md)的整数步骤。把判别式群写成循环群直和后，以正整数列表表示分量的阶，证明 D 挠子群的阶整除 $D^r$，及给定读数整除关系后的判别式界。这里输入的 m 为读数的绝对值，未假定其符号。

共十条定理，均逐项打印公理。未形式化几何、张量收缩图的归约或外部预印本。
