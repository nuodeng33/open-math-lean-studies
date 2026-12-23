# 第五章 · 频率桶的独立激活与积分

命名空间为 `MultiplicationBudget.WeightedActivation`。对应研究提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 [WEIGHTED-FOURIER](../../MultiplicationBudget/general-degree/WEIGHTED-FOURIER.md) 中激活与测度估计。原文 SHA-256 为 `0d76623f5ff1d8ce1d52106e2f11c69ba779eed95a643867407a6763f6855a4c`。依赖 [FrequencyPacking](../FrequencyPacking/README.zh.md)。

## 有限激活律

给定有限桶指标集 $U$ 与非负数 $r_k$，每个桶独立地以 $1-\exp(-r_k)$ 的概率激活。[Bernoulli](Bernoulli.lean) 中 `ticket` 为激活集恰好等于 $V\subseteq U$ 的概率。`total` 验证概率和为 1，`factor` 对任意成对因子给出乘积期望公式。令
$$
 J_k=\{k,k+1,k+2\},\qquad J(V)=\bigcup_{k\in V}J_k,\qquad
 \mathrm{price}=\mathbb E 2^{-|J(V)|}.
$$

## 入口条件与结论

设 $M>0$，$B_k\subseteq[2^kM,2^{k+1}M)$ 为自然数集，$w$ 为其上的非负权。点 $x$ 在桶 $k$ 对中心 $q$ 合格，意为该桶严格过半的权在 $|\exp(2\pi ixz)-q|\le1/32$ 上。记不合格的桶为 $D(x,q)$。设复函数 $c$ 的值都在闭单位盘内，实函数 $f$ 在 $I=[-1/(4M),1/(4M)]$ 上可积，且每个 $x$ 和每个 $|c(x)-q|\le1/128$ 的 $q$ 满足
$$
 f(x)\le \exp\left(-\sum_{k\in D(x,q)}r_k\right).
$$
[Main](Main.lean) 的 `integral_bound` 证明 $\int_I f\le 2^{20}\mathrm{price}/M$。此处尚未指定 $f$ 的来源。应用时需验证逐点惩罚条件并控制 `price`。

[Activation](Activation.lean) 中 `expand` 把右侧写成事件 $V\cap D(x,q)=\varnothing$ 的概率。[Price](Price.lean) 逐项对闭集的示性函数积分，用 `FrequencyPacking.simultaneous` 估计带内合格交集的测度。最后由至多 $2^{20}$ 个网点求和，因此无需对 $x$ 作可测选点。
## 空目录复验

使用经 `Legacy4371/verify.py` 重建核验的核心目录 `CORE`。在仓库根目录下执行

```bash
d=$(mktemp -d)
export LEAN_NUM_THREADS=1
export MF25_REPLAY_LOCK="$HOME/mf25-4371/heavy-replay.lock"
mkdir -p "$(dirname "$MF25_REPLAY_LOCK")"
python3 -IB Monograph/WeightedActivation/check.py --core-build "$CORE" \
  --build-dir "$d/checked" --report "$d/records.json" --replay-lock "$MF25_REPLAY_LOCK"
```

[本包校验器](check.py) 先核对并从源码重建 7 个 FrequencyPacking，再通过[公共校验器](../verify_package.py) 检查本包。上游 7 个模块及本包 5 个模块逐一通过 `lean --trust=0`、警告视为错误、禁用两种自动隐式参数和 `leanchecker -v` 重放。本次作者复验从空目录编译全部模块。本包 5 个模块和上游 0 个模块当次逐一重放，上游其余 7 个模块对照此前已逐一重放的空目录构建（FrequencyPacking 的 7 个）。逐项核对工具链、源码、重放记录及新旧 .olean、.olean.private、.olean.server、.ir、.ir.sig 的字节摘要。上游模块名到各后缀文件摘要的映射 SHA-256 为 `de01d82e73b30984e28e765bd47fcf8ca223d2ae4f9bbbffcd2f38912cb642a4`。上列公开命令会重新执行全部重放。[Audit](Audit.lean) 对本包每条声明同时检查 `collectAxioms` 和 `#print axioms`。共 29 条局部声明，含 21 条定理常量及 15 条源码具名证明。27 条依赖 `Classical.choice`、`Quot.sound`、`propext`，2 条依赖 `propext`。这是证明作者的复验，独立数学校核和独立盲审另计。

|对象|SHA-256|
|---|---|
|5 个 Lean 源与 check.py 的文件名到摘要映射| `db12875d4a495f0419b5d00c1a9ad8305c411d60452e89e66af537a696465854` |
|7 个上游模块名到摘要映射| `55c5cddae6dc23ab557badaa15902b6d3cbc872ac9a6620c639ff4fc8cb8ad75` |
|check.py| `231790408d70c4696799ea1cfcfe2db0753479747e0bccdf55ff9622d8925cc3` |
|[AUDIT.json](AUDIT.json)| `0dd21908a3bb81aa118f89f11cf89341b0388f14464f2398a87fe15e59b415d0` |
|[DECLARATIONS.tsv](DECLARATIONS.tsv)| `5e768d53f36fa317dcf8748f4cd2677382cd23365a4234e84fc3d24b2cf3bd8d` |
|可用 --report 复算的逐项记录| `843c910d657fa1cd50ccff22a35ca22614f1908afae82ecdd85a2af7a5acea4e` |

映射按键排序，用无空格紧凑 JSON 取摘要。Lean 4.37.1 编译器提交为 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib 为 `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。
