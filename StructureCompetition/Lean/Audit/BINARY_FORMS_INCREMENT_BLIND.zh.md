# BinaryForms 第八至十批增量第四关

## 判定与输入

复核通过 `StructureCompetition.BinaryForms.TensorCases` 的 120 源闭包。相对 [Classification 的独立复验](BINARY_FORMS_BLIND.zh.md) 新增 39 源。原报告 SHA-256 `4ac97ed4c041f652e6391375935b05ad3ce6a12298e0108bc335e62b2fe8e2f6`，保持原样。本次新增覆盖所有平衡型的构造、等距等权和分类，核范数对偶等号与临界轨道数，以及真实数组上的对称球面分类、精确距离和最近张量全集。三次最佳改善的另一方向与其余非极值点的二次速率均不在本次 120 源内。

研究基线固定为 `084c682fdabdd61b3dacb44b6bfecb195a22f322`。复核者独立于源码作者。数学对照沿用原报告的三个研究稿，新增重点为 `StructureCompetition/BINARY-BALANCE.md` §§3–4、6 与 `StructureCompetition/BINARY-CLASSIFICATION.md` 的张量结论。两稿 SHA-256 分别为 `840f00ec548deb817bbccf6cc4554431e5a4bfcc2a8edfef5e55164fd27a2fe4` 和 `e6c365db6d6e5c961226886e90a565cd88ea649f26f1b6bcb494d39c5724ff59`。该核对是独立模型复验，未声称人类审稿。

## 数学核验

### 任意平衡型

- [CommonSite](../StructureCompetition/BinaryForms/CommonSite.lean) 的 `Lift.rigid` 要求两组代表在同一射影区间右端有共同支点、值和权重相等，第一组至少三点。通过差型的非零系数支撑、符号变化与重零点排除不同型。这里将一组支撑与其反射比较，共同值和权重的条件都用到了。[Mirror](../StructureCompetition/BinaryForms/Mirror.lean) 单独处理右端与开区间内点，跨越反足时计入次数奇偶性。[Spacing](../StructureCompetition/BinaryForms/Spacing.lean) 将所有相邻间隔以及末点到首点加 $\pi$ 的间隔都证明为 $\pi/k$。
- [BalanceLaw](../StructureCompetition/BinaryForms/BalanceLaw.lean) 的 `balance_iff` 在 $d\ge3$ 时逐项给出双向分类。径向、单轴、正交双轴和 $k\ge3$ 的正规网格四类均可实现。`Admissible` 的 $e$ 是实数符号，对应原稿的 $(-1)^r$。$e=1$ 要求 $d$ 偶且 $2k\le d$，$e=-1$ 要求 $k\le d$ 且 $d-k$ 偶。非恒定的 `Support.complete` 证明支撑等于所有接触点且权重相同，连同先前的 `Support.unique` 得唯一性，不需要假设局部极大。径向的接触集是整个射影圆，不套用有限支撑唯一性。
- [GridWeights](../StructureCompetition/BinaryForms/GridWeights.lean) 与 [Congruence](../StructureCompetition/BinaryForms/Congruence.lean) 给出 $k\ge3$ 时的支点、归一化权重和数值。网格从 $s$ 起，步长 $\pi/k$。平方比值为 $b=2^{-d}\sum \binom dj$，其中 $0\le j\le d$ 且 $d-2j=rk+2kn$ 对某个整数 $n$ 成立。相减在整数环，保留负频率。各权重 $1/(kb)$。`regular_contacts` 的原区间是 $(s-\pi/k,s-\pi/k+\pi]$，`regular_contact_set` 再移到标准射影区间。单轴与双轴由 `Support.small_all` 分别取平方比值 $1,1/2$。

### 临界、对偶与轨道

- `CriticalPoint` 先要求谱为一，再对每一个与型正交的方向要求存在一个活跃角，其带符号方向值非负。量词次序是每个方向可选不同接触角。[ContactCone](../StructureCompetition/BinaryForms/ContactCone.lean) 给出该条件、`FirstOrder` 和平衡的等价。[Nuclear](../StructureCompetition/BinaryForms/Nuclear.lean) 以实二元对称型的谱单位球上 Bombieri 配对的上确界定义核范数并证明可达。[Duality](../StructureCompetition/BinaryForms/Duality.lean) 对任意非零实型 $P$ 证明谱与核范数乘积等于能量当且仅当谱归一化后的型平衡。下面的 `stationary` 去掉中间谓词，直接核对两端量词。
- [OrbitCount](../StructureCompetition/BinaryForms/OrbitCount.lean) 的轨道等价是轨迹 $f(t)=a g(et+b)$，其中 $a\ne0$ 且 $|e|=1$，含反射、旋转和整体缩放。标签为标准区间接触集的 `ncard`，另带一个表示偶次且轨迹所有值两两乘积非负的布尔值。径向无限集的 `ncard` 为零，有限非空支撑不会与它冲突。通过每个标签的实际代表和商集双射计数，偶次 $d+1$ 类，奇次 $(d+3)/2$ 类。临界值相同的轨道不会被强行合并。

### 实对称数组和整个最近点集

- [Arrays](../StructureCompetition/BinaryForms/Arrays.lean) 用 $\mathrm{Finset}(\mathrm{Fin}\ d)$ 记录词中第二个字母出现的位置，共 $2^d$ 个实坐标。对称性是任意位置置换保持数组。$P$ 在 $S$ 上的项是 $P_{|S|}/\binom d{|S|}$，逆映射由同层求和给出。[Frobenius](../StructureCompetition/BinaryForms/Frobenius.lean) 的配对遍历所有词，证明它恰为上述 Bombieri 配对。纯幂数组为 $a^{d-|S|}b^{|S|}$，其中 $a^2+b^2=1$，允许乘任意实数，包括零。近似对象属于这个对称纯幂锥。
- [TensorNearest](../StructureCompetition/BinaryForms/TensorNearest.lean) 对锥上的平方距离下确界证明取得，最近型到最近数组给出双射。外部 `all_nearest` 对称数组 $A$ 不必单位，任意待检数组 $B$ 无预设对称性，直接要求它等于某个最大绝对值方向的投影。方向系数是带符号轨迹值。零数组允许各个方向给出同一零投影。
- [TensorSphere](../StructureCompetition/BinaryForms/TensorSphere.lean) 让扰动遍历整个对称 Frobenius 单位球面。[TensorCases](../StructureCompetition/BinaryForms/TensorCases.lean) 在 $d\ge3$ 时给出两个结论。全局最坏仅为谐波，平方距离 $1-2^{1-d}$，最近数组恰有 $d$ 个，由同一个相位和整数倍 $\pi$ 条件给出双射。局部最坏且非全局时必有 $d=2n$，在球面上严格，平方距离 $1-\binom{2n}n/2^{2n}$，整个射影区间到最近数组全集为双射。径向型确实达到这一情形由 `Symmetric.classification` 给出。本次仅涉及实对称扰动和对称秩一近似。

## 空目录实测

按冻结 `Forms120.sha256` 逐个核对文件后，只复制这 120 个 Lean 源和三份项目配置到新的空目录。检查 81 个旧源码和全部三份配置与上批一致。独立提取导入图，唯一最上层入口为 `StructureCompetition.BinaryForms.TensorCases`。环境、固定提交和命令见 [前次记录](BINARY_FORMS_BLIND.zh.md)，重新核对九个依赖包。实际从源冷编译了全部 120 个模块。使用单线程、`--trust=0`、禁用两种自动隐式参数、警告即错，通过禁用构造扫描。重建的 81 个上游模块的 243 个对象逐字节与前次独立重放对象一致，重查每个重放日志。对新增 39 个模块逐一执行 `leanchecker -v`。核对重放前后全部 360 个对象哈希不变。

从 `import all` 的模块数据独立遍历常量。`collectAxioms` 和 `#print axioms` 结果逐条核等。由源码文件、行号、声明名匹配具名证明，另从单入口直接打印全部具名证明。复算结果如下。

|范围|全部常量|定理常量|源码具名|三公理|仅 propext|propext、Quot.sound|无公理|
|---|---:|---:|---:|---:|---:|---:|---:|
|原 81|780|673|481|732|40|1|7|
|新增 39|392|329|224|366|19|3|4|
|共 120|1172|1002|705|1098|59|4|11|

三公理指 `propext`、`Classical.choice`、`Quot.sound`。旧 780 条记录逐名核对到模块、行号、定理标志和公理列表。705 个具名证明都可经单入口打印，全部只依赖上述三项。另测的十项外部重述未计入上表，同样各自打印并重放其模块。

|对象|SHA-256|
|---|---|
|120 个文件名的 `sha256sum` 排序行|`22d4c3705fbce77b0defbeb1643c80991c43290d1773801585fca9ddf920f861`|
|仅新增 39 个文件的同格式清单|`209ad001c388d2e0d03dc2ee352f0df542fb00e6d4d749c65926900eac7824b5`|
|新目录 120 源与 3 配置的摘要映射|`dfceb0411cc795e9e63e5b922cd0e217605d8b30b5c31ddab075aa99772465c1`|
|旧 243 个对象摘要映射|`9a95a0fa72423c9f9270f997b362d8d79f20055e45646790902e76f440673220`|
|全部 360 个对象摘要映射|`235c31500a72b8200f8d324c505ac11a1a0d7673f4d4f95eb75b2b029866546d`|
|`import all` 独立审计文件|`1ca840b6d990d7bb056a8d1c7f36dcdf1fa0b608702e0d86261f10ca5afa4b35`|
|全部常量审计输出|`511d0bf9d4e2ec0009fab3a4f67a06a2e5ae44f051c468d56c71b793a23b8fa3`|
|直接打印 705 个名字的文件|`308bed5d7a5823d0b5575a106b84334780cc35ec600998cd195acce3228b3d60`|
|直接打印结果|`122138842257adb06a0a9fa191a095c168fe04659a11c37602893d72d96aecdd`|
|新增 39 条 `replaying 完整模块名` 排序行|`4e35bffe6d0ec0e0e0d4d85078a7c92025e528b4eb308f4228b52f92038f2f86`|
|合并 120 条同格式记录|`27660b297b0616ab2a9ef22109defc240cf594d8eb8feae75f517b7b81fee836`|
|下附 `ExternalIncrement.lean`|`44694cb594e2a00a81abd62c54f8e9b5c19d7923c70fb82d28d0a87df1c54068`|
|外部检验打印结果|`8b5424a927a457888dcc52afb32e5d388f5202c4e9a843f3f9fc7109a0c3b8d8`|
|外部检验重放输出|`457454f63f0d681b0160240dc07794234d6cb070657b29e1049a84cb29268301`|

清单按名字字节序排列，每行以 LF 结束。摘要映射以相对 `StructureCompetition/Lean` 的路径为键，正斜线，紧凑 JSON，按键排序，无尾换行。外部检查使用单入口，独立编译后执行 `leanchecker -v ExternalIncrement`。

```lean
module

public import StructureCompetition.BinaryForms.TensorCases

public section
namespace BinaryIncrement
open StructureCompetition.BinaryForms Polynomial Real
open scoped Polynomial
open Classical
variable {d k : ℕ} {P Q : ℝ[X]} {S : Finset ℝ} {w : ℝ → ℝ}
  {A B : ArrayTensor d}

theorem complete_support (hd : 3 ≤ d) (h : Support d P S w) (hn : Nonconstant d P) :
    (S : Set ℝ) = contacts d P ∧ (∀ x ∈ S, ∀ y ∈ S, w x = w y) ∧
    ∀ T v, Support d P T v → S=T ∧ ∀ t ∈ S, w t = v t :=
  ⟨(h.complete hd hn).1.symm,(h.complete hd hn).2,fun _ _ g => h.unique g hn⟩

theorem grid (h : Support d P S w) (hn : Nonconstant d P) (hs : 3 ≤ S.card) :
    ∃ e s a : ℝ, Admissible d S.card e ∧ |a|=1 ∧
      P=a • regular d S.card e s ∧
      S=(Finset.range S.card).image (fun j : ℕ => s+j*(π/(S.card:ℝ))) ∧
      ∀ x ∈ S, w x=((S.card:ℝ)*ratio d P^2)⁻¹ := by
  obtain ⟨e,s,a,adm,_,unit,eq,sites',weights,value⟩ := h.point hs hn
  exact ⟨e,s,a,adm,unit,eq,sites',by rw [value]; exact weights⟩

theorem construct (r : ℕ) (s : ℝ) (h : Admissible d k ((-1:ℝ)^r)) :
    let Y := regular d k ((-1:ℝ)^r) s
    Balanced d Y ∧ (contacts d Y).ncard=k ∧
      ratio d Y^2=(∑ j ∈ (Finset.range (d+1)).filter (residue d k r), (d.choose j:ℝ))/2^d :=
  ⟨regular_balanced h s,regular_contact_count h s,
    (regular_ratio h s).trans (critical_residue h.grid_pos r)⟩

theorem stationary (hp : P.natDegree ≤ d) (hn : P ≠ 0) :
    spectral d P*nuclear d P=energy d P ↔
      let Y := (spectral d P)⁻¹ • P
      ∀ Q : ℝ[X], Q.natDegree ≤ d → pair d Y Q=0 →
        ∃ t ∈ contacts d Y, 0 ≤ traceForm d Y t * traceForm d Q t := by
  have h : Form d P := hp
  rw [dual_equality h hn,←critical_iff]
  exact ⟨fun g => g.2.2,fun g => ⟨h.scale _,normalized_spectral h hn,g⟩⟩

theorem orbits (hd : 3 ≤ d) (hp : CriticalPoint d P) (hq : CriticalPoint d Q) :
    ((∃ a b e : ℝ, a ≠ 0 ∧ |e|=1 ∧ ∀ t, traceForm d P t=a*traceForm d Q (e*t+b)) ↔
      label d P=label d Q) ∧
    Nat.card (Quotient (byOrthogonal d))=(if Even d then d+1 else (d+3)/2) :=
  ⟨orbit_label hd hp hq,critical_orbits hd⟩

theorem array_coordinates (d : ℕ) :
    Set.BijOn (tensor d) {P : ℝ[X] | P.natDegree ≤ d} {A : ArrayTensor d |
      ∀ (σ : Equiv.Perm (Fin d)) (S : Word d), A (S.map σ.toEmbedding)=A S} ∧
    ∀ P Q : ℝ[X], (∑ S, tensor d P S * tensor d Q S)=pair d P Q :=
  ⟨tensor_bijective d,tensor_pair d⟩

theorem unit_sphere (hd : 3 ≤ d) (ha : Symmetric d A) (hu : frobSq A=1) :
    (∃ ε : ℝ, 0 < ε ∧ ∀ B : ArrayTensor d, Symmetric d B → frobSq B=1 →
      frobSq (B-A)<ε → errorTensor B ≤ errorTensor A) ↔
      let Y := (spectral d (toForm A))⁻¹ • toForm A
      Harmonic d Y ∨ RadialPoint d Y := by
  have local' := (ha.classification hu hd).1
  exact ⟨fun h => local'.mp ⟨ha,hu,h⟩,fun h => (local'.mpr h).2.2⟩

theorem all_nearest (ha : Symmetric d A) :
    NearestTensor d A B ↔
      ∃ t ∈ period, |traceForm d (toForm A) t|=spectral d (toForm A) ∧
        B=traceForm d (toForm A) t • purePower d (cos t) (sin t) := by
  have rep (t : ℝ) : tensor d (projection d (toForm A) t) =
      traceForm d (toForm A) t • purePower d (cos t) (sin t) := by
    rw [projection,tensor_scale,tensor_atom]
  constructor
  · intro h
    have hit : NearestTensor d (tensor d (toForm A)) B := by rwa [ha.represented]
    obtain ⟨Q,hq,rfl⟩ := (nearest_image d (toForm A)).surjOn hit
    obtain ⟨t,⟨ht,he⟩,rfl⟩ := nearest_iff.mp hq
    exact ⟨t,ht,he,rep t⟩
  rintro ⟨t,_,he,rfl⟩
  have goal := (nearest_image d (toForm A)).mapsTo
    (show projection d (toForm A) t ∈ closest d (toForm A) from
      (projection_nearest d (toForm A) he).1)
  change NearestTensor d (tensor d (toForm A)) (tensor d (projection d (toForm A) t)) at goal
  rwa [ha.represented,rep] at goal

theorem global_case (hd : 3 ≤ d) (h : WorstGlobal A) :
    errorTensor A=1-1/2^(d-1) ∧ {B | NearestTensor d A B}.ncard=d ∧
      ∃ a : ℝ, Set.BijOn (tensor d ∘ projection d (toForm A))
        {t ∈ period | ∃ j : ℤ, (j:ℝ)*π=a+d*t} {B | NearestTensor d A B} :=
  h.nearest hd

theorem local_case (hd : 3 ≤ d) (h : WorstLocal A) (hg : ¬WorstGlobal A) :
    WorstStrict A ∧ (∃ n, d=2*n ∧ errorTensor A=1-(Nat.centralBinom n:ℝ)/2^(2*n)) ∧
      Set.BijOn (tensor d ∘ projection d (toForm A)) period {B | NearestTensor d A B} :=
  h.nonglobal hd hg

end BinaryIncrement

#print axioms BinaryIncrement.complete_support
#print axioms BinaryIncrement.grid
#print axioms BinaryIncrement.construct
#print axioms BinaryIncrement.stationary
#print axioms BinaryIncrement.orbits
#print axioms BinaryIncrement.array_coordinates
#print axioms BinaryIncrement.unit_sphere
#print axioms BinaryIncrement.all_nearest
#print axioms BinaryIncrement.global_case
#print axioms BinaryIncrement.local_case
```
