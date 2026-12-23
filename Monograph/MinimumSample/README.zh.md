# 第五章 · 最小样本的精确尾和

命名空间为 `MultiplicationBudget.MinimumSample`。对应研究提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 [WEIGHTED-FOURIER](../../MultiplicationBudget/general-degree/WEIGHTED-FOURIER.md) 中最小位置估计。原文 SHA-256 为 `0d76623f5ff1d8ce1d52106e2f11c69ba779eed95a643867407a6763f6855a4c`。依赖 [DiscreteFourier](../DiscreteFourier/README.zh.md)。

## 外部量词

令 $A$ 为有限非空集，$x:A\to\mathbb N$ 为单射，$N=|A|$。独立整数变量 $Y$ 取自另一有限均匀空间。设 $t\ge4$，$N\ge 2t$，整数 $q$ 满足 $64t\le q\le65t$。记 $d(z)=|\{i:x_i<z\}|$。对任意实 $T$，假定对每个 $z\in x(A)$ 和整数 $a$ 均有
$$
 \Pr(|Y-a|\le z)\le 2^{25}\,2^{-T+8t(d(z)+1)/N}.
$$
[Main](Main.lean) 的 `integrate_minimum` 证明 $q$ 个独立均匀 $x$ 样本与 $Y$ 之和在任意整数处的质量至多 $2^{37}(t/N)2^{-T}$。区间质量假设由另行的频率估计提供。这里的结论允许 $x$ 含零，且不要求值域有统一上界。

## 最小位置与重复值

[Insertion](Insertion.lean) 与 [Conditional](Conditional.lean) 依次指定一个最小位置。固定其余 $q-1$ 个样本，其最小值记为 $M$。若指定位置确是最小且总和命中目标，则 $Y$ 属于半径 $M$ 的指定区间。再固定 $Y$ 后，指定位置至多有一个选择。因此单位置代价至多是该区间的质量除以 $N$。求和时允许几个位置同时最小。

[Smallest](Smallest.lean) 给出 $\Pr(M\ge z)=(1-d(z)/N)^{q-1}$。[Weight](Weight.lean) 用 $q-1\ge16t$ 证明
$$
 w(z)^2\Pr(M\ge z)\le1,\qquad w(z)=2^{8td(z)/N}.
$$
[Telescoping](Telescoping.lean) 对有限样本空间逐点移去当前最小值。若剩余占比由 $p$ 降为 $a$，则这一点对期望贡献至多 $2(\sqrt p-\sqrt a)$。这也适用于其余点具有相同最小值的情形。逐项相消得到 $\mathbb E w(M)\le2$。[Bound](Bound.lean) 合并各位置，最后利用 $2^{8t/N}\le16$。
## 空目录复验

使用经 `Legacy4371/verify.py` 重建核验的核心目录 `CORE`。在仓库根目录下执行

```bash
d=$(mktemp -d)
export LEAN_NUM_THREADS=1
export MF25_REPLAY_LOCK="$HOME/mf25-4371/heavy-replay.lock"
mkdir -p "$(dirname "$MF25_REPLAY_LOCK")"
python3 -IB Monograph/MinimumSample/check.py --core-build "$CORE" \
  --build-dir "$d/checked" --report "$d/records.json" --replay-lock "$MF25_REPLAY_LOCK"
```

[本包校验器](check.py) 先核对并从源码重建 8 个 DiscreteFourier、7 个 FrequencyPacking，再通过[公共校验器](../verify_package.py) 检查本包。上游 15 个模块及本包 8 个模块逐一通过 `lean --trust=0`、警告视为错误、禁用两种自动隐式参数和 `leanchecker -v` 重放。本次作者复验从空目录编译全部模块。本包 8 个模块和上游 0 个模块当次逐一重放，上游其余 15 个模块对照此前已逐一重放的空目录构建（DiscreteFourier 的 8 个、FrequencyPacking 的 7 个）。逐项核对工具链、源码、重放记录及新旧 .olean、.olean.private、.olean.server、.ir、.ir.sig 的字节摘要。上游模块名到各后缀文件摘要的映射 SHA-256 为 `51ecb014318d1c33d692f7e2af19c88b76b1bb93ea25e01c78f2c0f35173b680`。上列公开命令会重新执行全部重放。[Audit](Audit.lean) 对本包每条声明同时检查 `collectAxioms` 和 `#print axioms`。共 52 条局部声明，含 43 条定理常量及 20 条源码具名证明。44 条依赖 `Classical.choice`、`Quot.sound`、`propext`，7 条依赖 `propext`，1 条不依赖公理。这是证明作者的复验，独立数学校核和独立盲审另计。

|对象|SHA-256|
|---|---|
|8 个 Lean 源与 check.py 的文件名到摘要映射| `6242174f48934322d741f51d1ee8b7954bacd985b476f42298bb017be8122ad3` |
|15 个上游模块名到摘要映射| `5184f0e6b0648478e9ef4b914d03a6a53e24e12357cd1c597f1488ed8fec64f5` |
|check.py| `04541fa83cf997eee59cec3adfa34b2108e05f8ee44980df85395c8c3e79074b` |
|[AUDIT.json](AUDIT.json)| `45ac2ec89bd8813c1ae6d471edd8bea3709d62b327de4e445158f1699180c312` |
|[DECLARATIONS.tsv](DECLARATIONS.tsv)| `70486eec481388731c580bbc6d14c929a8b0e3610de8bb14c277c7d130cf019f` |
|可用 --report 复算的逐项记录| `4f58489d43a79d3c54bd5f3153b4a884ef4b3be0d417d11fb7984fd7cb48bb67` |

映射按键排序，用无空格紧凑 JSON 取摘要。Lean 4.37.1 编译器提交为 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib 为 `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。
