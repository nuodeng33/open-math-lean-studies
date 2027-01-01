# 四张三重覆盖的整数关系。三个阈值的 Lean 核验

对[第 175 份](./175-realized-thresholds.zh.md)取 $n=2$，四个分支点数依次为 $3(d+i)^2$，$0\le i<4$。令
$$
         L=\{v\in\mathbb Z^4:\ \sum_i(d+i)^2v_i=0\},\qquad
         w(v)=\sum_i(3(d+i)^2-2)|v_i|.
$$
形式化对象是这张实际整数表，以及表上生成所有关系的操作。对**每个整数 $d\ge1024$**，[TrioThree.thresholds](./TrioProof/TrioThree.lean) 同时给出
$$
\begin{aligned}
        N_1&=24d^2+72d+56,\\
        d^3/14&\le N_{\rm ctr}\le576d^3,\\
        d^4&\le N_{\rm ext}\le2304d^4,\\
        N_1&<N_{\rm ctr}<N_{\rm ext}.
\end{aligned}
$$
后两者用两条原始量词表述。任意足够的费用 $b$ 都满足下界，给定的上界本身即足够。不存在有限抽查或机器整数溢出的假设。

1. [TrioCore](./TrioProof/TrioCore.lean)、[TrioCost](./TrioProof/TrioCost.lean)、[TrioFirst](./TrioProof/TrioFirst.lean) 展开 $d$ 的三阶系数。若 $14w(v)<d^3$，则常数与一次项经取模必为零，整向量只能是 $(1,-3,3,-1)$ 的倍数。直接算出全部非零关系中的最小值。
2. [TrioSpan](./TrioProof/TrioSpan.lean) 定义整系数倍与加法闭包，证明低费闭包的每个向量坐标和为零。[TrioReduce](./TrioProof/TrioReduce.lean) 使用两份新行及有限差分行把任意输入的两个整坐标除四取余，再直接控制剩余费用，从而给出整生成。
3. [TrioAtom](./TrioProof/TrioAtom.lean) 证明 $((d+1)^2,-d^2,0,0)$ 同号不可分。[TrioBox](./TrioProof/TrioBox.lean)、[TrioPrune](./TrioProof/TrioPrune.lean) 证明过大的关系总能同时找到足够大的正负位置，能剥去一份二位置关系。[TrioExternal](./TrioProof/TrioExternal.lean) 定义同号相加闭包，证明真不可分关系一定要直接输入，并由坐标绝对值总和的良基归纳对任意整关系给出有限同号分解。

[独立核验记录](./TrioProof/AUDIT.txt)含 Lean 4.37.1 下十一份本地模块从源码重建，四十一条声明的标准三公理白名单审计，从总定理到其余四十条声明的实际证明依赖检查，本地模块逐一内核重放和总入口的全新重放。[核验脚本](./TrioProof/verify.py)使用单线程、零信任和警告视为错误。复核时在此包中执行以下命令，将目录替换为已有的同版本依赖目录。

```text
python verify.py --packages <mathlib-project>/.lake/packages
```

核验止于整数关系及两种生成操作。第 169、170、173–175 份从几何、Hodge 群到整数表的证明仍属于数学手证，包括所有混合幂上循环的代数实现。
