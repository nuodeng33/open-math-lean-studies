# 第十章共享读出第四关独立盲审

## 结论及其边界

以 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 `StructureCompetition/SHARED-READOUT.md` 为原稿，SHA-256 为 `00b97b8535c23698c046a30995b23640910d66d244b8b9282bb2fc72cd6e63a6`。先依原稿核对目标与量词，再检查实际代码。此次认可 §§1–2 的一般宽度结论、最优方向的弱收敛和 §3 的一般范数比较。式 (2) 及分布已由更强的无半代数假设版本覆盖。此次独立复现只涉及以下 31 个模块。§3 的四十四次特定族、§4 的嵌套例和不等宽球带定理均未按这批源码验收。

## 语义复核

- `Model` 中最外层在实际空间族的 $k$ 元组上取下确界，再在 $W$ 的整个单位球面上取上确界，内层对位置取最小值。单个目标到子空间的距离已允许逐目标改变线性读出。自适应量则允许逐目标选择子空间。重复位置在列表和经验概率中都保留。
- `Angles`、`Zone`、`Lower` 给出有限维实内积空间中全部 $k\ge1$ 的下界。若单个法向与乘积最大方向的绝对内积小于 $\sin(\pi/(2k))$，沿相应大圆可提前到达零点。将归一化乘积同振幅略大且相位略偏的余弦比较，出现 $k+1$ 个不同零点。除以 $\sin^k t$ 并换元为 $\cot t$ 后与次数矛盾。应用时每个法向都控制自己的残差算子，同一个单位目标同时见证这些下界。这里只需要等宽球带。余维二和逐目标同时延拓 $V,x$ 用在 `Upper.equal_list` 的网格构造，其中每个网格点预选一个实际空间。合并结果 `two_dimensional` 没有将所有竞争者限制在共同前缀内。
- `Grass` 和 `Optimize` 先在正交投影算子中取闭包。距离严格小于一给出两方向的单射，故极限投影可由同秩的投影逼近。最优列表存在于闭包中，实际族可任意逼近。式 (2) 的 `restrictedFamily` 先在实际族中要求 $V\subseteq S$。若倒转二者次序，原本不含 $V$ 的空间也可能贡献一个包含 $V$ 的极限。代码没有这处量词交换。
- `Spectrum` 允许任意最近角，含两个奇异值相同的情形。沿最小方向和其切向，两个残差相互正交。于是单项误差至少为 $\sigma|\sin(t-c)|$，入射时恰取等号。`Density` 与 `Envelope` 用紧集上入射最小值定义 $a$，用 $\sigma+n\operatorname{dist}(u(t),S)$ 的最小值形成连续下逼近 $g_n$。这一步既给可测性，又给带权积分的收敛。
- `LocalMass`、`WeightedCover` 先在 $[e,\pi-e]$ 控制质量，令 $e>0$ 固定以排除 $t-c=\pm\pi$。紧性和 $\operatorname{sinc}(0)=1$ 给每个覆盖位置一致的小误差估计。随后才恢复端点并令下逼近趋向 $a$。覆盖区间可重叠。`Quantiles`、`Inflation` 和 `MeasurableMesh` 的上界固定 $\theta$ 后将 $g_n+(a-g_n)/(\theta^2\delta)$ 等质量划分。若中间 $\theta$ 比例内无低价中心，该段权重至少 $1/\theta$，整格质量便至少为格长。若有低价中心，一致连续性使额外因子至多 $(1+2\theta)(1+\theta)$。这绕开了旧入口 `leading_constant` 对几乎处处连续性的要求。
- `universal_limit`、`optimal_iff`、`actual_distribution`、`universal_distribution` 同时检查了原族与闭包、误差比趋一与乘 $k$ 收敛两种表述。极限概率是 $(0,\pi]$ 上 $a(t)\,dt/\int a$，靠有界连续函数检验弱收敛。最近角可选两个端点之一。$k=0$ 的定义仅供序列索引。`Transport` 用连续偶函数检验无向方向的换框不变性。`Norms` 在目标归一化和误差两处同时采用任意范数，得到 $c/C,C/c$ 两侧换算及正的 $1/k$ 阶界。
- 为区分两个极限入口，独立考虑 $W=\mathbb R^2\subset\mathbb R^3,V=0$。取射影圆周上测度 $\pi/2$ 的闭无处稠密集 $C$，令 $b(t)$ 在 $C$ 上为 $1/2$，其余为 1。选 $S_t=\langle u(t),\sqrt{1-b(t)^2}\,u'(t)+b(t)e_3\rangle$。正交投影直接给误差 $b(t)|\sin(s-t)|$。每个空间只在一个射影方向入射，取闭包后 $C$ 上还可有第二个较高价极限，最小值仍为 $b$。该密度在正测度集上不连续。$w_1=1/2$，新极限公式给 $\lim k w_k=3\pi/8$。这一检验也说明不能从弱收敛直接推出任一有正测度边界的集合上的频率收敛。

## 干净重建和逐项核验

冻结代码取 Git 提交 `5a9765c88f20edba287290f6433166ee44b1dff3` 下 `StructureCompetition/Lean/`。复制源文件至另一个新目录，未带入任何项目对象。逐字节比对 Git 归档，并核对工作树仅归一化换行后的内容。固定 Lean 4.37.1 提交 `6be762c4573d467cf3159beda61a8e74cc269a36` 和 mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`，核实 Lake 清单九个依赖的提交号及跟踪文件干净状态。仅复用依赖包，`LEAN_PATH` 使用新目录、依赖对象目录和工具链目录。

按实际导入递归得到 `SharedReadout/` 25 个模块，另有 `Basic`、`MenuError`、`FiniteCover`、`NormRobustness`、`StructureCompetition.SharedReadout` 与 `Audit.AxiomsSharedReadout`。拓扑顺序逐源运行

```bash
export LEAN_NUM_THREADS=1
lean --trust=0 -DwarningAsError=true -DautoImplicit=false \
  -DrelaxedAutoImplicit=false -Dformat.width=1000000 -o "$file.olean" "$file.lean"
flock "$HOME/mf25-4371/heavy-replay.lock" leanchecker -v "$module"
```

31 份源码全部通过，无禁用证明捷径。首次校验脚本要求每次只有一行模块名，在总入口处报错。原始日志显示该入口还成功重放了同名目录内全部 25 个子模块。修正日志校验后逐名核对，要求该入口恰好 26 项，其余各恰好 1 项。31 次调用均成功，共 56 条重放记录，覆盖 31 个不同模块。核对重放前后 93 份 `.olean`、`.olean.private`、`.olean.server` 对象摘要不变。

独立以 `import all` 导入各模块。按 `env.header.moduleData` 枚举每个常量，逐一运行 `Lean.collectAxioms` 与 `#print axioms` 并比较完整名称和公理集合。业务包按源码行号对应 217 个具名证明，公开入口的 201 项全部匹配，另有 16 项私有证明。两个入口均无新增常量。

|范围|全部常量|定理常量|三项标准公理|仅 propext|仅 propext 与 Quot.sound|无公理|
|---|---:|---:|---:|---:|---:|---:|
|25 个业务模块|433|354|376|49|0|8|
|31 个模块合计|585|464|511|65|1|8|

三项标准公理指 `propext`、`Classical.choice` 和 `Quot.sound`。两遍对业务模块生成的逐常量记录完全相同。

|复算对象|SHA-256|
|---|---|
|25 个业务源| `4ee3f42ff4e23aae4da7d253dd7c903b1f8c6c2dacb15d159e99751254d52529` |
|31 个 Lean 源| `0e2f7d712ded0954616adee6e16d279e006b674e1ac00cd07af58511b69cb7b2` |
|另计 lean-toolchain、lakefile.toml 与 lake-manifest.json| `c12c365cb3583dea8ebdbcf728a028b44cb0eba3682344d05114074759d45d60` |
|201 项公开打印记录| `6cc9f46ba53f6545f5c4dda87b077034a7641385f39f71ff53edd9dcbded687c` |
|433 项逐常量记录| `9bdf697eb4a6752f6d13a2de6e6979e22cc4b078acf1dc27260db301e8dceea3` |
|585 项逐常量记录| `0ccf3258eb46670e07592ca7f65eec11ffdcd2be31a3b31779b048a856f7b786` |

文件组摘要使用按斜线相对路径升序排列的行，每行是小写 SHA-256、两个空格、路径和 LF。逐常量记录按模块名排序导入、按 Lean 环境遍历顺序输出，字段为 `module,name,line,theorem,axioms`，行号取声明选择范围的起始行。以 Python 的 `json.dumps(rows,sort_keys=True,ensure_ascii=False,indent=2)` 另加一个 LF 取 UTF-8 摘要。
