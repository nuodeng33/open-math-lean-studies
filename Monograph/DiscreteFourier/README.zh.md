# 第五章 · 有限整数分布与实频率积分

命名空间为 `MultiplicationBudget.DiscreteFourier`。对应研究提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 [WEIGHTED-FOURIER](../../MultiplicationBudget/general-degree/WEIGHTED-FOURIER.md) 第 1、3 节与 [PIVOT-CONCENTRATION](../../MultiplicationBudget/general-degree/PIVOT-CONCENTRATION.md) 第 3 节。原文 SHA-256 分别为 `0d76623f5ff1d8ce1d52106e2f11c69ba779eed95a643867407a6763f6855a4c`、`0c4b01fd047d881cc9ccd4e89a478867204bd3acda2ad0f5a7e336d77f6a07f7`。依赖 [FrequencyPacking](../FrequencyPacking/README.zh.md)。

## 积分与点质量

在非空有限均匀空间上取任意整数随机变量 $X$。允许各值重复，允许负数。对实频率 $t$ 写
$$
 \phi_X(t)=\mathbb E e^{2\pi i t X}.
$$
[Transform](Transform.lean) 定义此函数和具有这种表示的函数类。[Products](Products.lean) 与 [Sampling](Sampling.lean) 显式构造独立和、取负、独立重复及二者各半的混合，证明相应的函数恒等式。

[Orthogonal](Orthogonal.lean) 积分每个整数频率，得到 $\int_0^1\phi_X(t)e^{-2\pi i ta}\,dt=\Pr(X=a)$。[Main](Main.lean) 因此给出任意自然数次独立和的最大原子上界。[Moments](Moments.lean) 在 $X$ 取值互异时算出 $\int_0^1|\phi_X|^2$ 恰为样本数的倒数。对另一个整数变量 $Y$，若其特征函数为实值，则
$$
 \int_0^1|\phi_X|^2\phi_Y=\Pr(X+Y=X')
 \le\sup_{a\in\mathbb Z}\Pr(X+Y=a),
$$
其中三次取样独立，$X'$ 与 $X$ 同分布。Lean 中按任意逐点上界来陈述，免去挑选最大值。

## 短区间

对任意 $M>0$、整数 $a$，[Main](Main.lean) 的 `interval_probability` 证明
$$
 \Pr(|X-a|\le M)\le16M\int_{|t|\le1/(4M)}|\phi_X(t)|\,dt .
$$
这也覆盖以 $a$ 为右端点、长度为 $M$ 的区间。取 $u=1/(8M)$。[Short](Short.lean) 对每个 $|z|\le M$ 利用余弦下界，得
$$
 \left|\int_{-u}^{u}e^{2\pi i t z}\,dt\right|\ge u.
$$
令 $z=X-a$，对模平方取平均，等于在短区间上迭代两次积分差频特征函数。[Triangle](Triangle.lean) 平移内层积分，利用差频落在 $[-2u,2u]$，外层只需乘以长度 $2u$。最后除以 $u^2$ 正好给出 $16M$。此证明以短区间积分的平方直接完成平滑。
## 空目录复验

使用经 `Legacy4371/verify.py` 重建核验的核心目录 `CORE`。在仓库根目录下执行

```bash
d=$(mktemp -d)
export LEAN_NUM_THREADS=1
export MF25_REPLAY_LOCK="$HOME/mf25-4371/heavy-replay.lock"
mkdir -p "$(dirname "$MF25_REPLAY_LOCK")"
python3 -IB Monograph/DiscreteFourier/check.py --core-build "$CORE" \
  --build-dir "$d/checked" --report "$d/records.json" --replay-lock "$MF25_REPLAY_LOCK"
```

[本包校验器](check.py) 先核对并从源码重建 7 个 FrequencyPacking，再通过[公共校验器](../verify_package.py) 检查本包。上游 7 个模块及本包 9 个模块逐一通过 `lean --trust=0`、警告视为错误、禁用两种自动隐式参数和 `leanchecker -v` 重放。[Audit](Audit.lean) 对本包每条声明同时检查 `collectAxioms` 和 `#print axioms`。共 77 条局部声明，含 69 条定理常量及 45 条源码具名证明。63 条依赖 `Classical.choice`、`Quot.sound`、`propext`，10 条依赖 `propext`，4 条不依赖公理。这是证明作者的复验，独立数学校核和独立盲审另计。

|对象|SHA-256|
|---|---|
|9 个 Lean 源与 check.py 的文件名到摘要映射| `cea6a6143b344573b7a6df29775626d6d1b7e731fd4fbfb7bcdf4c931bf3b44c` |
|7 个上游模块名到摘要映射| `55c5cddae6dc23ab557badaa15902b6d3cbc872ac9a6620c639ff4fc8cb8ad75` |
|check.py| `231790408d70c4696799ea1cfcfe2db0753479747e0bccdf55ff9622d8925cc3` |
|[AUDIT.json](AUDIT.json)| `9205a9f25e7ff2562176cd1588c0c45d66225922314146c5907465d22167edeb` |
|[DECLARATIONS.tsv](DECLARATIONS.tsv)| `010958a6d57975394d39d629c869254ed183a680a5ce4aae648e9c342c039d81` |
|可用 --report 复算的逐项记录| `dff5d6ecd01ced5f910d4661e82ffca81e3a457ba76b9f4a1053d51ace85aeb6` |

映射按键排序，用无空格紧凑 JSON 取摘要。Lean 4.37.1 编译器提交为 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib 为 `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。
