# 第五章 · 二分区间上的频率排斥

命名空间为 `MultiplicationBudget.FrequencyPacking`。对应研究提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 [WEIGHTED-FOURIER](../../MultiplicationBudget/general-degree/WEIGHTED-FOURIER.md) 第 3 节与 [PIVOT-CONCENTRATION](../../MultiplicationBudget/general-degree/PIVOT-CONCENTRATION.md) 第 3 节。两份原稿的 SHA-256 分别为 `0d76623f5ff1d8ce1d52106e2f11c69ba779eed95a643867407a6763f6855a4c`、`0c4b01fd047d881cc9ccd4e89a478867204bd3acda2ad0f5a7e336d77f6a07f7`。本包直接使用 Mathlib。

[Main](Main.lean) 的 `simultaneous` 任取 $M>0$、有限指标集 $U\subseteq\mathbb N$、每个指标处的有限整数集 $\mathcal B_k\subseteq[2^kM,2^{k+1}M)$ 及在各集合上非负的实权重。对固定复数 $q$，若 $\mathcal B_k$ 中落在
$$
  |e^{2\pi i\xi z}-q|\le 1/32
$$
内的点权重严格超过一半，就称 $\xi$ 在这一组通过检验。令 $J_k=\{k,k+1,k+2\}$。则在 $|\xi|\le1/(4M)$ 中同时通过 $U$ 内全部检验的频率集合有测度至多
$$
 M^{-1}2^{-|\bigcup_{k\in U}J_k|}.
$$
可取空指标集。零总权重的组不会通过检验。每个整数格 $j$ 对应区间 $[\log_2 M+j-2,\log_2 M+j-1]$，三格足以覆盖同组任意点的 $[\log_2 z-2,\log_2 z]$。相较原稿的十九单位区间与相位中心，本证明采用三格及复平面网格，给后续指数估计留出不同常数。

[Majority](Majority.lean) 证明每组检验的通过集合闭，且两次通过的频率有一个共同点。[Phase](Phase.lean) 用正弦下界证明 $|x|\le1/2$ 时弦长至少 $4|x|$。[Cells](Cells.lean) 因而能对每一个被覆盖的整数格排除一段相差二倍的距离范围。

[Diameter](Diameter.lean) 与 [Dyadic](Dyadic.lean) 对任意实数集合证明以下体积界。从长 $L$ 的区间开始，通常把每段分成两个半长区间。在排除距离 $(L/2^{j+1},L/2^j]$ 的层，当前段中所有点的直径至多为段长的一半，取下确界作左端就能用一个半长区间覆盖。这一层令总覆盖长度减半。因此只需计入被排除的不同层，重叠也无需修正。

[Grid](Grid.lean) 另给出单位圆盘的至多 $2^{20}$ 个中心。任一 $|y|\le1$ 都离某中心不超过 $1/128$。当 $|x|=1$ 且 $x$ 未通过该中心的检验时，$1-\operatorname{Re}(x\bar y)\ge1/8192$。这些常数供后续加权估计使用。
## 空目录复验

使用经 `Legacy4371/verify.py` 重建核验的核心目录 `CORE`。在仓库根目录下执行

```bash
d=$(mktemp -d)
export LEAN_NUM_THREADS=1
export MF25_REPLAY_LOCK="$HOME/mf25-4371/heavy-replay.lock"
mkdir -p "$(dirname "$MF25_REPLAY_LOCK")"
python3 -IB Monograph/FrequencyPacking/check.py --core-build "$CORE" \
  --build-dir "$d/checked" --report "$d/records.json" --replay-lock "$MF25_REPLAY_LOCK"
```

[本包校验器](check.py) 通过[公共校验器](../verify_package.py) 检查本包。本包 8 个模块逐一通过 `lean --trust=0`、警告视为错误、禁用两种自动隐式参数和 `leanchecker -v` 重放。[Audit](Audit.lean) 对本包每条声明同时检查 `collectAxioms` 和 `#print axioms`。共 74 条局部声明，含 62 条定理常量及 33 条源码具名证明。60 条依赖 `Classical.choice`、`Quot.sound`、`propext`，11 条依赖 `propext`，2 条依赖 `Quot.sound`、`propext`，1 条不依赖公理。这是证明作者的复验，独立数学校核和独立盲审另计。

|对象|SHA-256|
|---|---|
|8 个 Lean 源与 check.py 的文件名到摘要映射| `a302e48740795aa570a26f680bce5861cd7e2b39167ed0acaeb9b9784592c5b4` |
|0 个上游模块名到摘要映射| `44136fa355b3678a1146ad16f7e8649e94fb4fc21fe77e8310c060f61caaff8a` |
|check.py| `8f1cb5323db9f43ca2a67bd34c9d77dd69746d2141b5b32fc8b0e6d4673f00cf` |
|[AUDIT.json](AUDIT.json)| `a23385abfedd6b926a345766c70c718261002199d8c00530b628c3ed23b5080c` |
|[DECLARATIONS.tsv](DECLARATIONS.tsv)| `983bd156ba09468479da271c8153298e5948586c2e24f717aecbdcb1b27ada0f` |
|可用 --report 复算的逐项记录| `55b3398b12e6851aa0b02b5e3b2d457aa2fc6998290f187ba16d775639abef17` |

映射按键排序，用无空格紧凑 JSON 取摘要。Lean 4.37.1 编译器提交为 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib 为 `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。
