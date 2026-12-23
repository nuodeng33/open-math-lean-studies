# 第五章 · 费用分布的显式耦合和区间估计

命名空间为 `MultiplicationBudget.CostTransport`。对应研究提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 [COST-STABILITY](../../MultiplicationBudget/general-degree/COST-STABILITY.md) 第 4 节及稳定性定理，SHA-256 为 `8d5e67e854285f30107ada2832ae5d915e541b8912afba5e3f17493a9d151558`。条件和归一化见 [CostFlatness](../CostFlatness/README.zh.md)。完整的原始子列接口见 [StableProfiles](../StableProfiles/README.zh.md)。

## 主定理

[Main](Main.lean) 的 `cost_stability` 证明，令
$$
 \mu=N^{-1}\sum_i\delta_{c_i/K},\qquad
 \nu=\tfrac12\,\mathrm{Leb}|_{(0,2]},
$$
则二者是概率测度。存在 $\mathbb R^2$ 上具有这两个边缘分布的概率测度 $\pi$，且
$$
 W_1(\mu,\nu)\le\int|x-y|\,d\pi(x,y)\le3187\sqrt{\sigma}.
$$
任意实区间 $J$ 满足
$$
 \left|\frac{\#\{i:c_i/K\in J\}}N-\frac{|J\cap[0,2]|}2\right|
 \le226\sigma^{1/4}.
$$
`OrdConnected` 同时覆盖开、闭、半开、单点、无界及空区间。经验测度对相同费用重复计数。

## 测度构造

[Intervals](Intervals.lean) 与 [Share](Share.lean) 对每个对数位置 $t$ 按原时间划分 $(0,2]$。若 $F(t)>0$，第 $i$ 段为
$$
 I_i(t)=\left(\frac{2F_{<i}(t)}{F(t)},
                 \frac{2(F_{<i}(t)+\rho_i(t))}{F(t)}\right].
$$
长度为零的段取空集。若 $F(t)=0$，各段贡献均为零。[Density](Density.lean) 证明平面密度
$F(t){\bf1}_{I_i(t)}(v)/2$ 可测可积，其沿 $v$ 的积分为 $\rho_i(t)$，总质量为一。[Column](Column.lean) 将这个测度经 $(t,v)\mapsto(c_i/K,v)$ 推前。[Uniform](Uniform.lean) 在任意可测集上核对第二边缘求和的结果，[Coupling](Coupling.lean) 以 $1/N$ 归一化，得到第一边缘为 $\mu$、第二边缘为 $\nu$ 的 `plan`。

[Bill](Bill.lean) 在密度非零处使用
$$
 K|v-c_i/K|\le|2F_{<i}(t)-c_i|+2+2|F(t)-K|.
$$
各项积分由上游式 (9)、门数和误差交叉项控制。[Wasserstein](Wasserstein.lean) 将 $W_1$ 定义为具有给定边缘和有限一阶运输费用的概率耦合的费用下确界，先证明具体耦合的费用有限，再以其见证上界。

## 端点原子

对下集 $L$，一对坐标的归属若不同，则 $\sup L$ 位于这两个坐标之间。[Crossing](Crossing.lean) 由此得到，一对距离小于 $\delta$ 的坐标若跨过切口，第二个坐标必在宽 $2\delta$ 的闭窗口内。积分后，下集误差至多 $\delta+\int|x-y|\,d\pi/\delta$。每个区间都能写成两个嵌套下集的差，[Discrepancy](Discrepancy.lean) 因此给出两倍的误差界。取 $\delta=56\sigma^{1/4}$ 即得结论。这里只对连续均匀测度忽略零测端点。
## 空目录复验

使用经 `Legacy4371/verify.py` 重建核验的核心目录 `CORE`。在仓库根目录下执行

```bash
d=$(mktemp -d)
export LEAN_NUM_THREADS=1
export MF25_REPLAY_LOCK="$HOME/mf25-4371/heavy-replay.lock"
mkdir -p "$(dirname "$MF25_REPLAY_LOCK")"
python3 -IB Monograph/CostTransport/check.py --core-build "$CORE" \
  --build-dir "$d/checked" --report "$d/records.json" --replay-lock "$MF25_REPLAY_LOCK"
```

[本包校验器](check.py) 先核对并从源码重建 24 个 BudgetAsymptotics、11 个 Connections、12 个 CostFlatness、20 个 CutRanks、19 个 LocalFlags、19 个 ProjectiveSections、29 个 ReverseBounds、22 个 Specialization、12 个 StableProfiles、43 个 TaperedConstruction、31 个 Variations，再通过[公共校验器](../verify_package.py) 检查本包。上游 242 个模块及本包 14 个模块逐一通过 `lean --trust=0`、警告视为错误、禁用两种自动隐式参数和 `leanchecker -v` 重放。本次作者复验从空目录编译全部模块。本包 14 个模块和上游 0 个模块当次逐一重放，上游其余 242 个模块对照此前已逐一重放的空目录构建（CostFlatness 的 12 个、LocalFlags 的 19 个、Packing 的 180 个、StableProfiles 的 12 个、ProjectiveSections 的 19 个）。逐项核对工具链、源码、重放记录及新旧 .olean、.olean.private、.olean.server、.ir、.ir.sig 的字节摘要。上游模块名到各后缀文件摘要的映射 SHA-256 为 `a42ddb12f8df5226a712161641f9fdc7055e9a648d49e44fd31f6f5e5aefb239`。上列公开命令会重新执行全部重放。[Audit](Audit.lean) 对本包每条声明同时检查 `collectAxioms` 和 `#print axioms`。共 125 条局部声明，含 101 条定理常量及 61 条源码具名证明。107 条依赖 `Classical.choice`、`Quot.sound`、`propext`，15 条依赖 `propext`，3 条依赖 `Quot.sound`、`propext`。这是证明作者的复验，独立数学校核和独立盲审另计。

|对象|SHA-256|
|---|---|
|14 个 Lean 源与 check.py 的文件名到摘要映射| `22bbdcd78cb6d878fdaef88e058d64c3b3c69e470e993d3fc16691594ae21ae8` |
|242 个上游模块名到摘要映射| `f16ee1409a8b127f4c910defe8e2fc1bbe686eada31ea2e5cd016c7b142741f1` |
|check.py| `d17d0734bb6a83a79fc5b1eaff04d51030965753317bf6f8e4caba599a921582` |
|[AUDIT.json](AUDIT.json)| `e613dbf9a80aa03ef1e7291286fda3d8c76a29d7605bb28d4aed0f0bb4023686` |
|[DECLARATIONS.tsv](DECLARATIONS.tsv)| `224ef95c486eba2bceff7b84ea314ca4328865f7ddd41b79d52181a5090a4603` |
|可用 --report 复算的逐项记录| `4b52b37c496f42ca5659445f450994f004d7fc49ec185e780a109fa555558f04` |

映射按键排序，用无空格紧凑 JSON 取摘要。Lean 4.37.1 编译器提交为 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib 为 `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。
