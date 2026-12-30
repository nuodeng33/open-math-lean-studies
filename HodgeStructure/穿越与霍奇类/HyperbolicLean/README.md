# 十双曲平面的整数证书

配合[双平面识别稿](../CircuitGeometry/03-光滑双平面的两份表.md)第 2 节。采用整二次式 $Q(v)=v_0v_1+\cdots+v_{18}v_{19}$，避免模二时除法。

[HyperModel.positions](./HyperAll.lean) 对每一个 $3\le k\le19$ 都给出同一套整数向量 $b_1,\ldots,b_{k-1}$。末位设为
$$
                b_k(t)=-\sum_{i<k} b_i+t e_{18}.
$$
所得结论对整数系数 $a_i,z$ 和任意模数 $n$ 同时成立。

1. 所有向量的 $Q$ 均为一。任意线性组合 $\sum a_i b_i+z b_k(t)$ 的 $Q$ 都不依赖 $t$，故特别得到全部双线性交数的一致性。
2. 对 $t=1$，该组合被 $n$ 整除当且仅当所有系数均被 $n$ 整除。
3. 对 $t=0$，该组合被 $n$ 整除当且仅当所有 $a_i$ 与 $z$ 模 $n$ 相同。
4. 只要缺一个位置，两个条件等价。若 $n$ 不整除一，则全一系数在 $t=0$ 时给模 $n$ 关系，在 $t=1$ 时不能给出关系。

[HyperModel](./HyperModel.lean) 定义稀疏整数线性测试。[HyperFirst](./HyperFirst.lean)、[HyperLast](./HyperLast.lean)、[HyperTop](./HyperTop.lean) 含 17 组整数坐标及左逆证书。每一组只核验固定整数等式，使用 `decide +kernel`。随后 [HyperReduce](./HyperReduce.lean) 和 [HyperEqual](./HyperEqual.lean) 对任意模数与任意系数证明上述结论，不依赖有限素数枚举。

几何所需的 K3 超越格在模 $n$ 下等距于此整模型的模 $n$ 约化，以及扭子与除子类的几何标记，仍由手证提供。本包没有在实数上把两种不同签名的格强行识别。

## 核验

使用 Lean 4.37.1 和 [verify.py](./verify.py) 指定提交的已编译 Lake 依赖，在本目录执行
```powershell
python verify.py --packages '../Lean/.lake/packages'
```

脚本于空目录用 `--trust=0 -j1 -DwarningAsError=true` 重编，检查 76 份声明、32 条实际证明路径和 8 个本地模块回放，再执行 `leanchecker --fresh HyperAudit`。见[记录](./AUDIT.txt)及[独立观察器](./PATHS.txt)。
