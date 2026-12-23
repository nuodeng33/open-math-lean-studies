# 第五章有限整数分布的区间傅里叶估计的独立重建

**第四关通过，范围限于下列声明。** 核对研究提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 `MultiplicationBudget/general-degree`。

- `WEIGHTED-FOURIER.md` 原文 SHA-256 为 `0d76623f5ff1d8ce1d52106e2f11c69ba779eed95a643867407a6763f6855a4c`。
- `PIVOT-CONCENTRATION.md` 原文 SHA-256 为 `0c4b01fd047d881cc9ccd4e89a478867204bd3acda2ad0f5a7e336d77f6a07f7`。

## 原稿与 Lean 结论

核对 PIVOT-CONCENTRATION 第 3 节式 (3) 和 WEIGHTED-FOURIER 第 3 节式 (6) 的积分步骤。对有限类型 A 上整数值函数 x，`mass` 为距整数中心 a 至多 M 的平均指示值。端点保留，半径取 M。非空 A 时为均匀抽取的实际概率。若原问题关注长度 M 的任意区间，可在所含整数中任取一点作中心，区间内所有整数离该点至多 M。无整数时概率为零。

`interval_probability` 对任意 M>0 给出常数 16M 乘 |ξ|≤1/(4M) 上特征函数模的积分。核对短区间半宽取 1/(8M)，减去整数中心不改变模，两次积分形成三角形支撑。另有 `atom_bound` 和 `convolution_bound` 在 [0,1] 上估计单点概率。外部模块将任意次独立和直接代入区间估计，指数为自然数。此处不含频率覆盖与加权活化。

## 独立核验

私有目录 `~/mf25-4371/bmbudgetBlind.Is6a78Hw/DiscreteFourierRepro`。Lean 4.37.1 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。新建空构建目录，复用经独立清洁重建及逐项重放的上游共 7 个模块，按来源分为FrequencyPacking（7）。核对导入闭包、源文件、编译产物和各自的复验记录。核心源摘要 `987529b58cb5ff4d43152c9d2b4f3c43e099f4c5927b617cccd55462bdc6961c`。

重新编译本包 9 个模块，全部通过 `--trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false` 和逐模块 `leanchecker -v`。逐个核对 `#print axioms`、直接依赖与声明位置，共 77 个互异常量，含 69 个定理常量，其中源码具名证明 45 个。4 项使用 零项公理、63 项使用 Classical.choice、Quot.sound、propext、10 项使用 propext。重算的 `AUDIT.json` 与 `DECLARATIONS.tsv` 和形式化工作树逐字节一致。

在保留源与独立上游的私有副本中，从空的 `checked` 开始可按以下命令复核。全量重建上游用[包内命令](../DiscreteFourier/README.zh.md)。

```bash
export LEAN_NUM_THREADS=1
python3 -IB ../chain.py verify DiscreteFourier >build.log 2>&1
python3 -IB ../chain.py seal DiscreteFourier
python3 -IB cross.py
python3 -IB ../prove.py >outside.log 2>&1
```

## 外部引用测试

以下独立下游模块也已通过相同选项的编译、公理检查和单独重放。

```lean
module
public import DiscreteFourier.Main

open MultiplicationBudget DiscreteFourier FrequencyPacking MeasureTheory
public section
namespace Outside

theorem interval_convolution {A : Type} [Fintype A] (x : A → ℤ) (n : ℕ)
    {M : ℝ} (pos : 0 < M) (a : ℤ) :
    mass (samples x n) a M ≤ 16*M*(∫ t in band M, ‖fourier x t‖^n) := by
  simpa only [fourier_samples,norm_pow] using interval_probability pos (samples x n) a

end Outside
```

## 复核摘要

前两项按键排序的紧凑 JSON 取摘要。

|对象|SHA-256|
|---|---|
|本包 Lean 源及 check.py 的文件名到摘要映射|`cea6a6143b344573b7a6df29775626d6d1b7e731fd4fbfb7bcdf4c931bf3b44c`|
|上游模块名到源码摘要映射|`55c5cddae6dc23ab557badaa15902b6d3cbc872ac9a6620c639ff4fc8cb8ad75`|
|`DiscreteFourier/AUDIT.json`|`9205a9f25e7ff2562176cd1588c0c45d66225922314146c5907465d22167edeb`|
|`DiscreteFourier/DECLARATIONS.tsv`|`010958a6d57975394d39d629c869254ed183a680a5ce4aae648e9c342c039d81`|
|`records.json`|`dff5d6ecd01ced5f910d4661e82ffca81e3a457ba76b9f4a1053d51ace85aeb6`|
|`GRAPH.json`|`22120d9a96a08b27cc0cb1e2fee42d30fb67952657c54eca2c24ab9b9713f67d`|
|`PROVENANCE.json`|`c5172484350f7fa67b931c8d350baf94a61fe12c896e6ffb58f94e286af81898`|
|`ARTIFACTS.json`|`659981dc00784c11c2b06a578af940663a593ee5d428efa14dd42a4241d29de3`|
|`SEALED.json`|`257f29828436d80ec63c123256f64ad37f5b9297c0a2d245e0ba671741034afa`|
|`../chain.py`|`47884577532506ed955647879151a852f57f9a19b63d540ad8064905a6670b4c`|
|`cross.py`|`5bfc97e6c37148f16fa05291353e5ef66cbf5705a8a5df6957c7759ea311c67b`|
|`../prove.py`|`07fb983b825a0cd379eaf30483419e6f40ab297d1393b49dbb5daa8635291685`|
|`Outside.lean`|`29870b5be647b323f172571a8039f2efab87b37aabe562320531fce3dfc0cac9`|
|`outside.log`|`e7b5feb8b89e906989ece3d3b3916d58447f5b7422eef488325322ca998b8e2b`|
