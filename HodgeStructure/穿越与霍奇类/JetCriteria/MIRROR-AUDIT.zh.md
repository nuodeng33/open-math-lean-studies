# 参数相连性的 Lean 核验范围

[MirrorProof](./MirrorProof) 使用 Lean 4.37.1。入口 [Mirror.Atlas.Compare.same](./MirrorProof/MirrorBridge.lean) 对任意特征零域，取 $d=m+4$、$n=m+2$ 及两张映射数据。它从原始配对递推、最高阶方程系数、局部读数和全局函数性质等输入，推出
$$
 x=h y,\qquad h^d=1,\qquad x^d=y^d,\qquad h=Dx/Dy.
$$

**具体的形式化边界如下。**

1. [MirrorTable](./MirrorProof/MirrorTable.lean) 用比 324 第三节更短的证明。记 $B_{ij}$ 是第 $i,j$ 阶导的配对，$Y=B_{0n}$。输入包含总次数低于 $n$ 的配对为零、交型的奇偶、$Dx,Y$ 非零、沿任一共同导子 $D$ 有
$$
    DB_{ij}=Dx(B_{i+1,j}+B_{i,j+1}),\qquad
    2(1-x^{n+2})B_{0,n+1}=(n+1)(n+2)x^{n+1}Y .
$$
最后一条来自把 324 (1) 同顶式配对，低阶项全部消失。形式证明先推 $B_{i,n-i}=(-1)^iY$，再逐个推
$$
       Dx\, B_{i,n+1-i}=(-1)^i(Dx\,B_{0,n+1}-i\,DY).
$$
用末项的反序号得到 $2Dx\,B_{0,n+1}=(n+1)DY$，所以 $D(Y(1-x^{n+2}))=0$。此步无须行列式、Wronski 式或 Abel 公式。

2. [MirrorLocal](./MirrorProof/MirrorLocal.lean) 明列几何输入。点集可无限，只指定有限共同极点集和一份包含根集的有限清单。要求非零有理函数的阶与首项按商和幂变化，处处阶零者为常数且首项等于自身，根除子次数等于 $d$ 倍极除子次数，局部参数导数的共有偏移和极点首项按实际分歧指数给出。在曲线上，若 $v$ 为局部参数，取任意非零有理向量场 $D$，则共有偏移为 $\operatorname{ord}(Dv)-1$，共有系数为 $Dv$ 的首项系数。
3. [MirrorBridge](./MirrorProof/MirrorBridge.lean) 另输入赋值的乘法律及非零导常数阶零、两份顶次配对换参后相差一枚在非极点处为单位的函数，并在每一非极点已知两图是否同属根集或已知分歧指数相等，两种信息任给其一。前者对应 325，后者对应 332。由第一步的导数结论推出线性阶数式。再用 [MirrorPole](./MirrorProof/MirrorPole.lean) 和 [MirrorRigid](./MirrorProof/MirrorRigid.lean) 逐点复原两份阶数和极点首项比，通过总次数相同推出每一极点处分歧指数也相同，得到 $Dh=0$ 和 $1-x^d=h^d(1-y^d)$。
4. [MirrorDiff](./MirrorProof/MirrorDiff.lean) 对上一步等式再微分。第一次约去非零因子得到 $x^{d-1}=(hy)^{d-1}$，第二次用 $Dx=D(hy)\ne0$ 得 $x^{d-2}=(hy)^{d-2}$，故 $x=hy$，代回即得 $h^d=1$。这是 325 第三节的纯微分版本。

另外，[MirrorTrace](./MirrorProof/MirrorTrace.lean) 核验 328 第二节的二阶矩阵对角交织计算，[MirrorJump](./MirrorProof/MirrorJump.lean) 从四份原始正整字求两端特征值表，检验六种置换的重数总计 $2601,1800,800,0,0,0$。前者不预设二阶矩阵交织算子，后者不直接填入谱表计算总计。

**尚未形式化。** 没有在 Lean 内构造射影曲线的局部参数、Gauss–Manin 联络、局部单值、固定部分和霍奇群，没有在其中证明代数循环存在。张量类型确实只有四份、各自重数及从几何到上述输入的步骤为手证。这里的核验不涵盖 334–341 的旗几何。

运行方式为在该包内执行 `python verify.py --packages /path/to/project/.lake/packages`。依赖版本见 [verify.py](./MirrorProof/verify.py)。九个本地模块均单线程、警告作错、信任级零重编。28 个定理逐一打印并检查公理，限于 propext、Classical.choice、Quot.sound。另用只读观察器核对 25 条依赖路径。全部模块经常规 leanchecker 再以审计模块执行 --fresh 内核重放。峰值提交内存 3119 MiB。[审计记录](./MirrorProof/AUDIT.txt) 的 SHA-256 为 `867c15127dd272fe98dc2e902214d6701b42f46a89b5c9556fd800e922c893b6`。
