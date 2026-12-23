# 第五章 · 任意实权分布下的枢轴阻碍

命名空间为 `MultiplicationBudget.DiffuseObstruction`。对应研究提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 [PROB-PACK](../../MultiplicationBudget/general-degree/PROB-PACK.md) 首段命题及第 1 至 5 节。原文 SHA-256 为 `1d7d10c4a60422fd9f09352e660a5304034136df9673c25d467fdb809177131b`。[SharpLimits](../SharpLimits/README.zh.md) 直接以构造出的分布证明了原模型第 6 节首项。本包复用其显式宽度估计，补齐给定分布的一般命题。

## 陈述

记 $T(n)=\log_2 n$、$E=n^2+4n+1-r$。取固定 $\gamma>0,\ C_0>0,\ C\ge0,\ \eta>0$。[Raw](Raw.lean) 的 `Prefixes` 从 $\langle1,X\rangle$ 出发，每步任取两个旧读出相乘并加入新寄存器，要求新乘积不在原空间中。操作数无序，允许中间升次和抵消。输出 $y\in V_n$ 次数为 $r$，通过第 $0$ 至 $r$ 行系数在 $\mathbb Q$ 上代数独立的条件。任取 $p\le(1-\gamma)n$，在 $V_p$ 的若干枢轴上给出有限实权分布 $\mu$，且
$$
 \max_z\mu(z)\le C_0/n,\qquad
 \max_z\mu^{*L}(z)\le n^{-(2+\eta)}
 \quad(L\in\mathbb N,\ L\ge C T(n)).
$$
`raw_witness` 将这些数据映入 [Witness](Witness.lean)。只需支撑中每个次数有一个该次的非零旧读出。允许附加零次，也允许以重复标号描述同一原子。卷积是独立有序样本的全体质量乘积按和归并，参见 [Distribution](Distribution.lean)。

`bounded` 对每个固定实常数 $D$ 给出统一 $N$，满足上述条件且 $E\,T(n)\le Dn^2$ 的点都满足 $n\le N$。[Main](Main.lean) 的 `sequence_bound` 对 $E=O(n^2/T(n))$ 的序列给出统一界，`impossible` 排除 $n\to\infty$。域、程序、切口和分布均可随序列下标变化。$r=O(n^2)$ 以及总费用界已由 [Valid.charges_le](../Variations/TangentCut.lean) 推出。费用用实际相对导数秩亏损，证明不以超越次数公式为前提。

## 实权化及时间窗口

[Rounding](Rounding.lean) 在有限索引集 $A$ 上将每个索引复制 $\lfloor(N+|A|)\mu_i\rfloor$ 次。总数至少 $N$，各频率不超过原权重乘以 $1+|A|/N$。对选好的单一卷积长度 $L$，先取 $N$ 使此因子及其 $L$ 次方都至多 2。[FiniteLaw](FiniteLaw.lean) 展开乘积与求和得到两项质量界同时至多放宽两倍。允许零权重和无理数，未将所有长度同时换成某个固定分母。

取整数 $K>D$。[Parameters](Parameters.lean) 选整数 $h\ge\max(12,K)$，使 $\gamma h\ge K+2,\ 32h\ge 2C_0,\ \eta h\ge2$。取 $t=\lceil T(n)/(16h^2)\rceil$，$128\cdot2^q\le t<256\cdot2^q$，再用预先固定的足够大 $j$ 保证 $L=2^{j+q}\ge C T(n)$。[Decay](Decay.lean) 从 $T(n)\ge8h^2t$ 推出 $2\cdot 2^{12ht}\le n^\eta$，所以两倍的放宽仍符合 [Pools](../Pools/README.zh.md) 所需原子界。

令 $g=\lfloor n/h\rfloor,\ k=n-g,\ f=16h\lfloor n/(16h^2t)\rfloor$。[Range](Range.lean) 与 [Calendar](Calendar.lean) 给出
$$
 E t\le n^2,\qquad E\le Kgf,\qquad p+(K+2)g\le n.
$$
在 $[p,k)$ 中费用不小于 $f$ 的门至多 $Kg$ 个，因此至少有 $g$ 个可用门，允许所有选择依赖前史。[Reserve](Reserve.lean) 用 $t\ge 2K$ 及 $ft\le n$ 得到 $Kf\le k+2$，从而保留充分多的乘子枢轴。

[Conflict](Conflict.lean) 先以参考值 $r_*=n^2+4n+1$ 实例化只涉及尺度的参数证书。对真正的 $r\le r_*$，降低低端检验阈值仍保留该证书的全部控制。最后的秩矛盾使用实际 $E$、实际程序和实际可达状态。参考值处没有假设存在满秩程序，也未向一般的 $D$ 加入 $D<1$ 限制。

## 空目录复验

使用经 `Legacy4371/verify.py` 重建核验的核心目录 `CORE`。在仓库根目录下执行

```bash
d=$(mktemp -d)
export LEAN_NUM_THREADS=1
export MF25_REPLAY_LOCK="$HOME/mf25-4371/heavy-replay.lock"
mkdir -p "$(dirname "$MF25_REPLAY_LOCK")"
python3 -IB Monograph/DiffuseObstruction/check.py --core-build "$CORE" \
  --build-dir "$d/checked" --report "$d/records.json" --replay-lock "$MF25_REPLAY_LOCK"
```

[本包校验器](check.py) 先核对并从源码重建 24 个 BudgetAsymptotics、11 个 Connections、20 个 CutRanks、34 个 Packing、32 个 Pools、29 个 ReverseBounds、14 个 SharpLimits、22 个 Specialization、43 个 TaperedConstruction、31 个 Variations，再通过[公共校验器](../verify_package.py) 检查本包。上游 260 个模块及本包 13 个模块逐一通过 `lean --trust=0`、警告视为错误、禁用两种自动隐式参数和 `leanchecker -v` 重放。本次作者复验从空目录编译全部模块。本包 13 个模块和上游 0 个模块当次逐一重放，上游其余 260 个模块对照此前已逐一重放的空目录构建（Packing 的 214 个、SharpLimits 的 14 个、Pools 的 32 个）。逐项核对工具链、源码、重放记录及新旧 .olean、.olean.private、.olean.server、.ir、.ir.sig 的字节摘要。上游模块名到各后缀文件摘要的映射 SHA-256 为 `e0b8e3bd94aea7ee12830500ef6c2352b5bd20e7da3531146598d10d7149398b`。上列公开命令会重新执行全部重放。[Audit](Audit.lean) 对本包每条声明同时检查 `collectAxioms` 和 `#print axioms`。共 129 条局部声明，含 95 条定理常量及 37 条源码具名证明。120 条依赖 `Classical.choice`、`Quot.sound`、`propext`，8 条依赖 `propext`，1 条依赖 `Quot.sound`、`propext`。这是证明作者的复验，独立数学校核和独立盲审另计。

|对象|SHA-256|
|---|---|
|13 个 Lean 源与 check.py 的文件名到摘要映射| `5232b6eeffce6b84f546bed1424a6e3a9ee17c0b1c81c7566a0786ccaef4b21c` |
|260 个上游模块名到摘要映射| `0372175cf9c8524f55f9028359a0ac8ca3faebf6c3dcd7e3fac88e1279540509` |
|check.py| `3048c889c3d2d64e7c58af112f1847ab627a1863bb32019c8f738f3d5fd0c45a` |
|[AUDIT.json](AUDIT.json)| `8c728863a01f04e16eaf0b70ef620d686664529743d2f841d53addafbf0b3066` |
|[DECLARATIONS.tsv](DECLARATIONS.tsv)| `357f24c17213a22b3ca475395f395417d1c576ba51e665228e059f327f422c44` |
|可用 --report 复算的逐项记录| `31d26583cec96a63dde1fe42669d94316c996df8700ad51833c14a1c8e3d7e87` |

映射按键排序，用无空格紧凑 JSON 取摘要。Lean 4.37.1 编译器提交为 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib 为 `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。
