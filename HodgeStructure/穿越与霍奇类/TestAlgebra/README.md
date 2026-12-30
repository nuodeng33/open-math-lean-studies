# 有限方向测试的两个代数步骤

配合 [KummerInput 第 180 份](../KummerInput/180-testing.md)至第 185 份。两份 Lean 文件独立，使用 Lean 4.37.1 自带的 Std。可在本目录依次运行

```powershell
lean --trust=0 -j1 -DwarningAsError=true Symmetry.lean
lean --trust=0 -j1 -DwarningAsError=true Price.lean
```

* [Symmetry.lean](./Symmetry.lean) 核验非交换矩的首阶完全对称。以第 181 份 (3) 的标量推论、各算子的自伴性和低阶极化消失判别为输入，证明任意相邻换位、任意置换对首个可能非零矩均无影响，并得到全部更低阶配对逐项消失。没有把算子两两交换作为假设。
* [Price.lean](./Price.lean) 核验各级维数增益相加、第 183 份整数最优化的两端及取等、比较倍式的有限截断和八点例的候选范围。

两个文件共十五条定理，逐项打印公理。这里只形式化上述代数步骤。Koszul 序列、稳定性、复数极化原理、曲线的几何构造与极值定理的完整证明仍为手证。[整数与有理数计算](../KummerInput/185-moments.py)只用 Python 标准库，独立复算三张秩表及一批不同次数的例子。
