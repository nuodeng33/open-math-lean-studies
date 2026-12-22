# 第五章反向界的独立复现

**第四关通过。** 对照 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 下 `MultiplicationBudget/general-degree/` 的 [ROBUST-GROWTH](../../MultiplicationBudget/general-degree/ROBUST-GROWTH.md) §1、[ENERGY](../../MultiplicationBudget/general-degree/ENERGY.md) §§1–5、[ENDPOINT-LOSS](../../MultiplicationBudget/general-degree/ENDPOINT-LOSS.md) §1 和 [SECOND-TERM](../../MultiplicationBudget/general-degree/SECOND-TERM.md) 开头的模型区别。复现对象为 [ReverseBounds](../ReverseBounds/README.zh.md) 冻结批。二项渐近式适用于有次数上限的三种模型。原始无上限模型取得高次枢轴的必要条件。

## 重建边界

在独立临时目录复制校验器及源，复用已由 `Legacy4371/verify.py` 通过的核心 `v3clean`，对核心核对固定源与环境。包的输出目录从空目录开始，单线程，`lean --trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false`。实际运行命令如下，`CORE` 为上述核心路径，`LOCK` 为每模块共享的重放锁。

```bash
export LEAN_NUM_THREADS=1
python3 -IB ReverseBounds/check.py --core-build "$CORE" --build-dir "$PWD/checked" \
  --report "$PWD/records.json" --replay-lock "$LOCK"
```

未传 `--record`。导入图中的 11 个 `Connections`、24 个 `BudgetAsymptotics`、43 个 `TaperedConstruction` 和 32 个 `ReverseBounds`，合计 110 个模块分别完成编译和 `leanchecker -v`，核对两组各 110 个重放或编译名。Lean 4.37.1 提交 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib 提交 `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。复现完成后，32 源及校验器再次逐字节对照工作树一致。

|对象|核对的 SHA-256|
|---|---|
|32 个 Lean 源和 `check.py` 的文件名到摘要映射|`1fbd1ebe6c90d3904ac5a3bebaf7bb373e190e196ab07e6542a8f2f3025d7f12`|
|78 个上游模块名到摘要映射|`0e745a3a4215e2e4621c460b8703020faa81b1a017368c9c0b7ce98bb2aa3724`|
|`AUDIT.json`|`f8fd7f8f7b61320d5f5e50deb73b9be85cf80b6adf4ae4d828e8cc08dd228d73`|
|`DECLARATIONS.tsv`|`371346219bcf9357da904ecce61dfaa010be2bc35414dc48af911ec630b1f1e6`|
|独立生成的 `records.json`|`6075595a3d71831a822abfbb5aaeb3e76d0bb121519407f6d60213faa05b5a6e`|

前两行按键排序后紧凑 JSON 散列。逐行匹配 183 条具名证明的文件、行号、公理及直接本地依赖，空依赖栏按照表内 `-` 处理。全部 390 条模块常量记录中有 304 条定理记录。356 条依赖三项标准公理，27 条仅依赖 `propext`，7 条依赖 `propext`、`Quot.sound`。全部均经 `collectAxioms` 和逐项 `#print axioms`。

**计数注意。** 390 条记录对应 388 个不同常量名。`level.eq_1` 分别在 `Obstruction` 与 `Filled` 产生，`power.eq_1` 分别在 `Energy` 与 `Truncate` 产生。另建独立审计源，用 `import all ReverseBounds.Audit` 遍历各模块常量，比较两处重复名的 `ConstantInfo.type` 和 `value? true`，均完全相等。两项都是自动方程定理，具名证明无重复。统计按模块记录时为 304 条定理，按不同名称时为 302 条。

## 独立核对主链

1. 从真实实系数程序族取点时，`Point` 和 `Independent` 在全体实值函数环中选择避开非零有理多项式取值的素理想，再取商的分式域。`Packets` 与 `Apply` 将每个成员的真实程序补足，逐门映入域并保存上限。最高行通过代数独立性保持非零。`attainable_auto` 给出无上限模型与自动上限 \(2^m\) 的同一输出集。
2. 删除落在旧空间的冗余门，保留 \(n\le m\) 门。新枢轴 \(z\) 是减去旧向量后能取得的最低次数，允许小于已有较大枢轴。设较大操作数的次数为 \(a\)，旧集合为 \(D\)。对第二个操作数，仅记录满足 \(j\le a\) 且 \(a+j\le z\) 或 \(j\le a\) 且 \(a+j\in D\) 的枢轴。系数线性泛函消去记录域后，若剩余最高行非零，乘第一个操作数后该行恰落回应当记录的两种情形之一，矛盾。故每门可省
   \[
     c_i=2\#\{j\in D:j>a\}+
     \#\{j\in D:j\le a,\ a+j>z,\ a+j\notin D\}.
   \]
   加入最后读出并用代数独立性，\(r+\sum c_i\le n^2+4n+1\)。这里对实际超越次数的损失只取下界。
3. `Charge` 中可能未计费的旧行 \(j\) 用 \(a+j\) 抵扣。此映射为单射，非零低行与所配高行分属互斥集合。两条带状密度的重叠和至多一。令 \(N(M)\) 为最终的 \(1<z\le M\) 的枢轴数，\(c=\sum c_i\)。`Threshold` 对所有 \(1\le d\le M\) 统一给出 \((N(M)-d)_+^2/(\log_2(M/d)+2)\le c+n\)。右侧计入全部门。原稿 ENERGY 里任意子族逐门费用的版本另需论证。
4. `Truncate` 允许 \(z\le a\) 时取宽度参数零。\(2d\le z<4d\) 至少保留半个质量，\(4d\le z\le M\) 保留全部质量，依整数互异性总损失至多 \(3d\)。`sharp_dual` 对 \(u\ge0,\ 2\le d\le M\) 给出
   \[
     2u(N(M)-3d)\le c+n+u^2\log_2(M/d).
   \]
   令 \(T=\log_2m,\ V=\log_2 T,\ K=m/T,\ L=m^2/T-m^2V/T^2\)。取 \(u=K,\ d=\lceil K/4\rceil,\ M=Bm^2\)。对数区间长度的附加常数为 2，\(6Kd\) 提供 \(3K^2/2\) 及取整损失。合并得
   \[
     r\le m^2-L+(7/2+\log_2 B)K^2+9m+2K(n-N(M)).
   \]
   追踪 `records.json` 的直接依赖可从 `all_capped_signals` 和 `necessary_tail` 都回到 `sharp_dual`、`coverage`、`signal_upper`、`point_of_no_relation`。最后一项在有上限时消失。
5. `cappedAll` 的低次目标仍共用同一原始乘积上限 \(r\)。`cappedReal` 和 `cappedD` 分别用恰好 \(r\) 次输出的实稠密性和无非零有理关系。三者依次非减。充分大时下界 \(m^2-L-49K^2\)，上界 \(m^2-L+5K^2\)。更精细的分母余项上极限界是 \(7/2\)。未采用 ENDPOINT-LOSS 的低次整段优化，未得 \(5/3\)。
6. 无上限时，固定正整数 \(B\)、实数 \(A\)、\(\delta>0\)。充分大的 \(m\) 下若 `NoIdentity m r` 且分母余项超过 \(7/2+\log_2B+2A+\delta\)，则存在代数独立域点及实际域上记录，严格大于 \(Bm^2\) 的枢轴数超过 \(AK\)。这不排除这些高枢轴，也没有推出无上限模型的反向二项渐近式。

作为附加算术检查，从 \(D=\{0,1\}\) 出发，穷举五步以内每次 \(a\in D,\ 2\le z\le2a,\ z\notin D\) 的抽象记录，枚举 \(2\le M\le\max D,\ 2\le d\le M\)。把两段密度分别拆成半权区间，直接按区间交长积分。共 2,004 个记录节点，含 462 个 \(z<a\) 步，19,904 个能量检查和 126,324 个截点检查均通过，浮点容差 \(10^{-10}\)。该抽样覆盖抽象记录的一个有限子类。正式结论以上述全称 Lean 证明为准。
