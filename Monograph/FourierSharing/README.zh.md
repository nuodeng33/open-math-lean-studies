# 第五章 · 共用首来源的加权傅里叶积

命名空间为 `MultiplicationBudget.FourierSharing`。对应研究提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 [WEIGHTED-FOURIER](../../MultiplicationBudget/general-degree/WEIGHTED-FOURIER.md) 第 1 节。原文 SHA-256 为 `0d76623f5ff1d8ce1d52106e2f11c69ba779eed95a643867407a6763f6855a4c`。依赖 [DiscreteFourier](../DiscreteFourier/README.zh.md)。

## 有限组与实指数

给定两两不交的非空有限自然数集 $P_i$，设 $P$ 为并集元素总数，$j$ 为指定首组。记各组均匀分布的特征函数为 $\phi_i$，$\psi_i=(\phi_i+\phi_j)/2$。[Main](Main.lean) 的 `reduce` 假设
$$
 t\ge4,\quad K>0,\quad P\ge tK/2,\quad P\le12|P_j|,\quad
 L_i\ge2,\quad |P_i|\le2L_i K,\quad T\le2t .
$$
其中 $P\le12|P_j|$ 由 `geometric_ratio` 在 $|P_j|\ge L_jK/2$ 与 $\sum_iL_i\le3L_j$ 下给出。具体取
$$
 q=\lceil64t\rceil,\qquad
 z_i=\left\lceil2^{40}\frac{|P_i|}{K}\log_2 L_i\right\rceil .
$$
对任意实 $h_i\ge2^{71} L_i\log_2 L_i$，存在有限均匀样本上的整数随机变量 $Y$，其特征函数严格等于非负函数 $B=\prod_i|\psi_i|^{2z_i}$。若 $q$ 个独立并集样本与独立的 $Y$ 相加后的每个点质量至多 $b$，则
$$
 \int_0^1\prod_i |\psi_i|^{h_i}\le b+12(t/P)2^{-T}.
$$
这里没有给枢轴大小或 $P$ 增设上界。原稿的第二组加权抽样在本证明中由 $Y$ 代替，各组所需权重由独立重复次数提供。

## 为积分误差预留两次方

[Mixture](Mixture.lean) 与 [Shared](Shared.lean) 设 $\alpha_i=|P_i|/P$。在每个频率上加权算术几何平均给出
$$
 \prod_i |\psi_i|^{16q\alpha_i}
 \le\big((1+|\phi|)/2\big)^{8q}\le|\phi|^{2q}+2^{-q},
 \qquad \phi=\sum_i\alpha_i\phi_i .
$$
最后一步按 $|\phi|$ 是否至少为一半划分。大值一侧利用 $16x-(1+x)^4=(1-x)(x^3+5x^2+11x-1)$。

[Reserve](Reserve.lean) 另保留首来源的两次方。它与前式中的误差相乘后积分恰为 $2^{-q}/|P_j|$，避免了对来源总数和并集总量的额外限制。[Uniform](Uniform.lean) 将加权和识别为并集均匀分布的特征函数。[Integral](Integral.lean) 所用独立性由显式有限乘积空间实现。[Exponents](Exponents.lean) 与 [Scale](Scale.lean) 在原始实指数下逐项核对消耗及误差。主项 $b$ 的估计仍需最小样本与加权频率论证。
## 空目录复验

使用经 `Legacy4371/verify.py` 重建核验的核心目录 `CORE`。在仓库根目录下执行

```bash
d=$(mktemp -d)
export LEAN_NUM_THREADS=1
export MF25_REPLAY_LOCK="$HOME/mf25-4371/heavy-replay.lock"
mkdir -p "$(dirname "$MF25_REPLAY_LOCK")"
python3 -IB Monograph/FourierSharing/check.py --core-build "$CORE" \
  --build-dir "$d/checked" --report "$d/records.json" --replay-lock "$MF25_REPLAY_LOCK"
```

[本包校验器](check.py) 先核对并从源码重建 8 个 DiscreteFourier、7 个 FrequencyPacking，再通过[公共校验器](../verify_package.py) 检查本包。上游 15 个模块及本包 11 个模块逐一通过 `lean --trust=0`、警告视为错误、禁用两种自动隐式参数和 `leanchecker -v` 重放。本次作者复验从空目录编译全部模块。本包 11 个模块和上游 0 个模块当次逐一重放，上游其余 15 个模块对照此前已逐一重放的空目录构建（DiscreteFourier 的 8 个、FrequencyPacking 的 7 个）。逐项核对工具链、源码、重放记录及新旧 .olean、.olean.private、.olean.server、.ir、.ir.sig 的字节摘要。上游模块名到各后缀文件摘要的映射 SHA-256 为 `51ecb014318d1c33d692f7e2af19c88b76b1bb93ea25e01c78f2c0f35173b680`。上列公开命令会重新执行全部重放。[Audit](Audit.lean) 对本包每条声明同时检查 `collectAxioms` 和 `#print axioms`。共 100 条局部声明，含 73 条定理常量及 38 条源码具名证明。84 条依赖 `Classical.choice`、`Quot.sound`、`propext`，10 条依赖 `propext`，4 条依赖 `Quot.sound`、`propext`，2 条不依赖公理。这是证明作者的复验，独立数学校核和独立盲审另计。

|对象|SHA-256|
|---|---|
|11 个 Lean 源与 check.py 的文件名到摘要映射| `a72f0e0cef3bf6eec6f65eef93887277309d1e02652583499bc9a27305680652` |
|15 个上游模块名到摘要映射| `5184f0e6b0648478e9ef4b914d03a6a53e24e12357cd1c597f1488ed8fec64f5` |
|check.py| `04541fa83cf997eee59cec3adfa34b2108e05f8ee44980df85395c8c3e79074b` |
|[AUDIT.json](AUDIT.json)| `f79e3894b3b4715d1bcac4d3803d32dc4f9f97a75bbd45303c4df796c0e3b06e` |
|[DECLARATIONS.tsv](DECLARATIONS.tsv)| `1b59315a16dda8f42ea277e0fba63e12ff46f2b25f9aec0081613502973a73cd` |
|可用 --report 复算的逐项记录| `e8568225f6b0561f76366faec48c18cd519cb59d6fb692e9b216804a7d593d98` |

映射按键排序，用无空格紧凑 JSON 取摘要。Lean 4.37.1 编译器提交为 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib 为 `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。
