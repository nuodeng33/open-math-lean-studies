# P2 独立盲审 · 带符号秩一分解

**原稿的矩阵模型与主要数学结论通过核验。** 以 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 `SYMMETRIC.md` 全文为准，逐项核查有效原子、原始参数、保留直线三种输入，以及最大开限制和误差。未发现以预设标签替代真实连通分支、用充分条件替代充要条件、漏掉实数或复数情形、漏掉零权重或预算边界的情况。**交付提交 `bd25ca5eb430e0a52abbb394427ae9a545fcae9b` 的 56 个受检输入均与本次独立验证的内容相同。** 临时压缩包里旧清单的差异见下文。

本审查于 2026-12-22 在 WSL Ubuntu 完成。先从指定版本的三份原稿列出验收条件，再在新建空目录解包 Lean 源码和配置。原稿行号均以 `git show` 为准。未参考项目审计报告、进度表或其他评审结论。没有修改待审源码或使用原工程的本地编译产物。

## 1. 验收条件与结论

原稿中与 P2 相关的定义来自 `INTRINSIC.md` 第 10–34、44–73、97–107、142–149 行，及 `STABLE-CORE.md` 第 5–46、57–67 行。以下行号指 `SYMMETRIC.md`。表内“文件名.声明名”表示声明所在文件，不代表命名空间。文件名省略 `StructureCompetition/Symmetric/` 和 `.lean`。

| 原稿 | 从原稿提取的验收条件 | 独立核对所得的 Lean 证据 |
| --- | --- | --- |
| 3–19 | $n\ge2$，实对称或复 Hermitian，每槽秩至多一，允许零；整体可缩，最小成本为秩，联合像本身等于闭的秩不超过 $m$ 的集合。 | `Spectral` 32–41、92、164、542–546、753–757，`Atoms` 27、70–89、138、342、411，`Theorem1.least_budget`，`BoundaryErrors.effective_contractible`。最小成本在所有自然数上取，零矩阵包含空和。 |
| 23–30、34–67 | $2\le m\le n$ 时，稳健开当且仅当全部方向非零且独立。按顺序的符号词恰给出 $2^m$ 个分支，恰有 $m+1$ 个闭输出 $B_p$，联合覆盖且各有相对开私有邻域。 | `RawAndQuotient.robust_iff_independent`，`Elimination.robust_iff_full_rank`，`SignWords.wordFiber_image`，`FramePaths` 118、166、189，`ComponentErrors.output_signature`，`SchattenNorm.iUnion_sigFamily_eq_rankLocus`，`BoundaryErrors.private_neighborhood`。另用下附 `distinct` 在所有这些预算上直接验证闭输出数。 |
| 31–32、69–79 | $m=1$ 包括顶点，连通且相对恒等。$m>n$ 连通，闭输出为全空间。 | `Theorem1` 中 `effMap_one`、`robustLocus_one`、`theorem1_one`、`one_component_output`。`Spare` 173、205、230、240、248 给出额外槽、稠密性、唯一分支和全闭输出。下附 `sparePath` 进一步验证整个稳健开集道路连通。 |
| 81–86 | 方形预算下，任何完整细分至少需 $n+1$ 个策略，界可达。多一槽一个策略足够。 | `ComponentErrors` 102、128 与 `Spare.spare_output`。下界允许任意指标类型，要求每个子集落在某分支的闭包内且输出并稠密，结论是从 `Fin (m+1)` 到指标类型的嵌入。没有偷加有限性或预定签名。 |
| 88–100、126–138 | 原始输入允许任意实权、任意向量。$2\le m\le n$ 排除相关列。$m<n$ 时即使独立，零权重也破坏逐点开放。$2\le m<n$ 闭输出仍相同。投到有效原子在 $(0,v\ne0)$ 不开。 | `RawAndQuotient` 16–47、100，`RawThin` 46、105、215、252，`RawThinComponents` 156、189、210，`RawProjection` 18、30、47。相关列结论针对稳健开。独立列上严格矩形零权重的否定针对逐点开。 |
| 101–124 | 方形原始模型恰为独立且至多一个零权，单零可穿越，多零不逐点开。实域按行列式两向分支，复域一支。每支含所有非奇异输出，闭输出全空间。超额预算至少一支全闭输出。 | `RawSquare` 185、217、227，`RawSquareObstruction` 56、94、108，`RawSquareSubmersion` 60、87、121，`RawSquareOrientation` 44、96、115、120、125，`RawSquareComponents` 47、75、83，`RawSpare.raw_component_step`，`RawOvercomplete.raw_exists_full_output`。多零障碍容许其他权重也为零，覆盖全零权。 |
| 140–157 | 保留无向直线的关联空间到原子为适当、连通纤维的商映射。方形时楼上固定误差为零，楼下为正。严格矩形时三模型闭输出一致，有限 Schatten 范数下优势保留。 | `LineSpace` 62、77、95、114、130、142、171，`LineRaw.lineOf_quotient`，`LineQuotient` 70–98、107–163、206–242，`LineLocus` 31、52、66，`LineSquare` 94、108、123、145、166，`LineThin` 46、88–121，`RawThinComponents.raw_thin_schatten_gap`，`Policies` 21、38、51。已验证楼上的真实分支，包括复相位取商。 |
| 159–189 | $2\le m\le n$ 时最大开限制恰由支撑上的独立性刻画，含全零，可缩，任意正菜单容量的稳定误差等于自适应误差。 | `Support` 19、22、71、85、89，`SupportLift` 79、102、112、117、123、128、137，`StableMenus` 54、61、69、82、94，`RawThinNative.stable_native_norm`。直接证明第一次细化后稳定，且限制映到原联合目标为开映射。下附 `stableAttainment` 验证通用表示可实现该误差。 |
| 191–221 | $1\le t<\infty$ 为任意实数。按符号截断得到 $B_p$ 的精确距离，并由此求出 $W_\infty^t=1-m/n$、$W_1^t=1-\lfloor m/2\rfloor/n$。 | `Spectral.weyl_sub_of_posIndex_le`，`SchattenNorm` 235、440、607–613、990、1073、1206、1362，`ComponentErrors.component_schatten`，`RawThinNativeSummary.effective_native_schatten`。这是所选范数的单位球上真实分支菜单，取整用自然数除法。 |
| 199–204 | $m=n$ 对每个范数都有严格优势。算子范数下 $m<n$ 两误差均为一，$m=n$ 任意漏掉一个签名的非空菜单误差恰为一。 | `RawThinNativeSummary` 92、220、239、273，`RawThinNativeOperator` 31、46、89，`SchattenNorm.opNorm_m_eq_n_omitting_signature`，`ComponentErrors.component_omission`。后一条逐个处理实际分支菜单，涵盖因重复签名而漏项的大菜单。 |
| 223–228 | $m=1$ 两个 $t$ 次幂均为 $1-1/n$，$m>n$ 都为零。嵌套预算下优势非单调。全空间唯一典型成本为 $n$。 | `BoundaryErrors` 34、47、58、66、93，`RawThinNativeSummary` 43、69、103。严格优势恰在 $2\le m\le n$，结合两端相等及下附 `nested` 即得非单调。典型成本判据是最小成本等于 $k$ 的集合在整个 Hermitian 空间有非空内部。 |

## 2. 容易混淆的定义、量词和证明范围

- **相对开及真实分支。** `OpenLocus.lean` 23–31 在每个源邻域上测试 `nhdsWithin (f p) (closure (Set.range f))`，再取源空间内部。`Components.lean` 34 从 `ConnectedComponents (robustLocus f)` 恢复原空间中的集合。有效输入为秩受限子类型的有限乘积，符号取迹的正负。`atomDir` 在零处为零，非零处的选择仅供代数表述，`Atoms` 240–264 给出外积分解与相差非零标量的唯一性。没有假定存在连续全局选向。
- **输出与误差。** `Basic.lean` 24–48 对各输出先取闭包，非空有限菜单先在给定目标处取最小，再在测试集上取上确界，最后对容量范围取下确界。自适应误差作用在输出并的闭包。`StableCore/CoreEquivalence.lean` 40–56 定义分支菜单。`NormRobustness.lean` 的 `RealNorm` 要求实绝对齐次性、三角不等式和正定性。`RawThinNative` 25–131 先通过同胚转移拓扑与分支，再选用对应的范数度量和球面。没有把矩阵逐元范数误当作算子范数。`j=0` 不在原稿菜单问题之内。
- **单槽与签名族。** `SchattenNorm.schatten_W_one_rpow` 的对象是 `sigFamily`。把其中 $m=1$ 直接当成有效模型会得出错误值。最终定理单独走 `one_schatten`，正负两边经顶点连通。$m=n$ 时，实际分支数量 $2^n$、不同闭输出数 $n+1$、唯一典型成本 $n$ 是三个独立结论。
- **表示和纤维。** `Raw` 保留零向量及零权重。`StoredRaw` 只在联系直线坐标时限制列非零。`LineSpace` 由迹为一的秩一正交投影表示，`lineOf_eq_iff` 对任意非零域标量取商。`lineIncidenceHomeomorph` 把“实权重和投影”与“直线和像落在该线上的原子”同胚识别，且投影到原子相容。单槽的非零纤维为单点，零纤维为全部直线。乘积纤维按槽取积，整个元组非零但含零槽时不能宣称纤维为单点。
- **稳定核。** `StableCore/Glaeser.lean` 32–39、156–195 的最大开限制固定原目标。这里 $M=O_f=P_1$，所有 $j\ge1$ 的细化均相同；没有假设 $M$ 自身在原空间开。原文引用的一般表示最小值定理在 `CoreEquivalence` 438、485 有拓扑表述，比较任意上层表示时要求相应分支类型非空。具体模型的稳定分支非空已证明。
- **定理与证明步骤。** 有效模型的局部开放由消元构造局部截面，支撑提升用逐槽消元和小谱原子填充。原始方形双零障碍用交换两坐标的扰动与伴随矩阵恒等式，避免假设其余权重非零。满列秩微分的像、零块及秩层切锥等式见 `RawSquareDerivative`、`RawSquareTangent`、`RawSquareRankCone.signed_frame_tangent`。这里证明的是切锥等式和微分满射等具体命题，未构造所有秩层的光滑流形图册，也未逐句重演原文正交化、逆矩阵极限或谱投影论证。截断矩阵和最优平谱见证在距离与菜单证明体内，未另立一般的最佳逼近选择器定理。
- **形式化边界。** 本次覆盖矩阵模型的拓扑、代数和数值命题。没有在 Lean 中另行编码半代数范畴、证明一般 Hardt 平凡化或一般维数稳定化，也没有另建二次网络的语法或电路成本体系。就本例而言，实坐标下 Hermitian 条件、秩上界、迹一、关联关系和投影都可由有限多项式条件表达，复数可拆为实虚部，故半代数适用性可直接人工核查。`M` 可用有限支撑划分及每层的秩等式描述。这部分是外部数学核对。原稿中关于建模选择的解释不计作额外 Lean 定理。

## 3. 独立复现结果

| 核查项 | 结果 |
| --- | --- |
| 工具链 | Lean 4.37.1，`6be762c4573d467cf3159beda61a8e74cc269a36`，Linux x86_64。Lake `5.0.0-src+6be762c`，mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。9 个包的 Git HEAD 全部匹配清单，前后无跟踪文件变动。 |
| 隔离 | 工作目录 `~/mf25-4371/blind-p2-A9bobdY4`，只链接 `~/mf25-4371/Lean/.lake/packages`。`LEAN_NUM_THREADS=2`，本地编译目录从空开始。 |
| 编译 | `lake build Audit.AxiomsSymmetric` 成功。Lake 报告 5729 个任务，包含依赖任务。 |
| 本地范围 | 41 个 `Symmetric/` 模块、`StructureCompetition.Symmetric`、9 个本地基础模块、生成的 `Audit.AxiomsSymmetric`，共 52 个。9 个基础模块为 `Basic`、`MenuError`、`FiniteCover`、`NormRobustness`、`OpenLocus`、`Components`、`Presentation`、`StableCore.Glaeser`、`StableCore.CoreEquivalence`。 |
| 严格检查 | 52/52 逐文件独立执行 `--trust=0 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true`，均无警告或错误。输入清单在复核前后相同。 |
| 内核重放 | `leanchecker -v StructureCompetition Audit.AxiomsSymmetric` 的实际重放列表与从导入递归提取的 52 项完全一致。采用 Lean 自带内核从各自导入环境重放本地声明。外部依赖使用锁定版本的现有构建，未全量从空环境重放 mathlib，未使用另一个内核实现。 |
| 公理 | 新生成的 489 个显式公开引理和定理逐名、逐序、去重比对，均恰为 `propext`、`Classical.choice`、`Quot.sound`。还从 Lean 环境独立遍历 50 个有声明的本地模块共 1448 项，其中 P2 有 1108 项，全部所用公理均在白名单内。P2 的非私有、非内部定理共 534 条记录，按名称去重为 533 个。除 489 个手写声明外有 39 个 `eq_1`、4 个 `congr_simp`、1 个 `ext_iff`。其中 `rawOutputs.eq_1` 同时由 `RawSquareComponents` 和 `RawThinComponents` 生成。 |
| 额外验收 | 附录的四条泛型推论及五项小维数实例在临时目录另行通过严格检查。实数 $n=m=2$ 有效分支 4 个、闭输出 3 个，原始分支在实数和复数上分别为 2 个与 1 个。复数 $n=2,m=3$ 的有效稳健开集道路连通。附录代码不属于冻结工程，未计入 52 或 489。 |

### 输入标识与冻结包差异

| 对象 | SHA-256 |
| --- | --- |
| 原稿 `SYMMETRIC.md` | `308b6130317cb563eb5a8844afd37a70fe03a6d7df0d3f209f857aaddd773fbb` |
| 原稿 `INTRINSIC.md` | `67ac499b9028c054fe446403edf8af1d7c32487dfe17e4a3d8e46be0e30919d2` |
| 原稿 `STABLE-CORE.md` | `5b245921b44641a36413199cb860709a4cd4aef07d255ff4a1f9df4e778806c7` |
| 临时输入 `p2i-lean.tar` | `34ad3e201f75f27ae2a004e8569f494836eb4c55ab0503babc7d711b1170dd9d` |
| 包内旧 `Audit/AxiomsSymmetric.lean` | `049463b646e97ff0d5436d08461351301ddf987587c3410f9b6c0a791c0d6a0f` |
| 独立生成及交付提交中的 `Audit/AxiomsSymmetric.lean` | `0afd03c5070d323f6fafc10d61ffa87007d5d422604dd7c04b9de73bb3ea666d` |
| `inputs.sha256`，52 个 Lean 文件及 4 个工程配置或脚本 | `1857307220c6f7897d5f2b1128132b11b2cac24a509a7c4f5d4ba83a3677e6e9` |
| `verify.py` | `294338a9b85c82646f355c5e9843aee6568ce2524595574a71e918c5b88d8bc9` |
| `lake-manifest.json` | `73f3652fd83cfbc77796adecb06d33d43b0cde2ef36cb9beff2ea9d7515b59c4` |

**临时输入的旧清单只有 401 条。** 独立执行 `python3 verify.py --generate` 后为 489 条，原 401 条全部保留，新增 11 个模块的 88 条。新增项包含方形直线模型、策略比较、原始坐标微分、秩层切锥和原生菜单等。用旧清单直接运行会低估检查范围。

**交付提交实际为 489 条。** 直接读取 `bd25ca5eb430e0a52abbb394427ae9a545fcae9b:StructureCompetition/Lean/Audit/AxiomsSymmetric.lean` 的 Git 原始字节，长度 33760，Git blob 为 `8d2823ccef04784db67476f63f28911e1f726748`，SHA-256 与独立生成文件完全相同。另以 `git hash-object` 对照该提交的 `git ls-tree`，本次 56 个输入逐一相符。故旧清单差异只属于临时包，本结论适用于上述交付提交中的 P2 导入闭包。没有把整本书或其他未导入模块计入此次验收。

## 4. 复现命令与附加检查

以下各段按顺序在同一 WSL Ubuntu 的 Bash 会话运行。`python3 verify.py` 仅用于生成，独立脚本负责限定 P2 范围和比对结果。

<details>
<summary>从原临时包建立隔离源树、核对依赖并构建</summary>

```bash
set -euo pipefail
export LEAN_NUM_THREADS=2
cd "$(mktemp -d "$HOME/mf25-4371/blind-p2-XXXXXXXX")"
pkg=/mnt/e/mf25-lean-backups/p2i-lean.tar
sha256sum "$pkg"
tar xf "$pkg" --exclude='.lake' --exclude='Audit/AxiomsSymmetric.lean' \
  --wildcards '*.lean' lean-toolchain lake-manifest.json lakefile.toml verify.py
mkdir -p .lake
ln -s "$HOME/mf25-4371/Lean/.lake/packages" .lake/packages
lean --version
lake --version
python3 verify.py --generate
sha256sum Audit/AxiomsSymmetric.lean
python3 - <<'PY'
import json, subprocess as s
for p in json.load(open('lake-manifest.json'))['packages']:
    here = '.lake/packages/' + p['name']
    assert s.check_output(['git', 'rev-parse', 'HEAD'], cwd=here, text=True).strip() == p['rev']
    assert not s.check_output(['git', 'status', '--porcelain', '--untracked-files=no'], cwd=here)
PY
lake build Audit.AxiomsSymmetric > independent-build.log 2>&1
tail -1 independent-build.log
```

</details>

<details>
<summary>递归枚举导入，逐个来源严格检查，核对白名单及实际重放列表</summary>

`inputs.sha256` 每行依次为 SHA-256、小写十六进制摘要后的两个空格、相对路径和 LF。路径按 Python 的 `sorted(Path(...))` 排序，再对该清单本身取 SHA-256。

```bash
cat > independent-check.py <<'PY'
import os,re,sys,json,hashlib,tarfile,subprocess,collections
from pathlib import Path
assert os.getenv("LEAN_NUM_THREADS")=="2"
root='Audit.AxiomsSymmetric'
def pathof(m):return Path(m.replace('.','/')+'.lean')
order=[]
def add(m):
    if m in order:return
    p=pathof(m)
    for q in re.findall(r'^(?:(?:public|private|meta)\s+)*import\s+([\w.]+)',p.read_text(),re.M):
        if pathof(q).is_file():add(q)
    order.append(m)
add(root)
inputs=sorted([pathof(m) for m in order]+[Path(i) for i in ('lake-manifest.json','lakefile.toml','lean-toolchain','verify.py')])
symFiles=set(Path('StructureCompetition/Symmetric').glob('*.lean'))
assert symFiles.issubset(inputs)
def digest(bs):return hashlib.sha256(bs).hexdigest()
def hashes():return ''.join(f'{digest(p.read_bytes())}  {p}\n' for p in inputs)
current=hashes()
Path('inputs.sha256').write_text(current)
print(len(order),len(symFiles),len(inputs),digest(current.encode()))
Path('module-list.txt').write_text('\n'.join(order)+'\n')
with tarfile.open('/mnt/e/mf25-lean-backups/p2i-lean.tar') as tf:
    for p in inputs:
        if p==pathof(root):continue
        assert tf.extractfile(str(p)).read()==p.read_bytes(),p
for p in inputs:
    if p.suffix=='.lean':
        forbidden=re.search(r'\b(?:sorry|sorryAx|admit|axiom|native_decide|implemented_by|unsafe|extern|allowUnsafeReducibility|mkSorry|run_tac)\b',p.read_text())
        assert not forbidden,(p,forbidden)
print('Source bytes and scan OK')
assert not re.search(r'\b(?:warning|error)(?:\([^)]*\))?:',Path('independent-build.log').read_text())
def run(args,name):
    print(' '.join(args))
    result=subprocess.run(args,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    log=Path(name+'.log');log.write_text(result.stdout)
    assert result.returncode==0 and not re.search(r'\b(?:warning|error)(?:\([^)]*\))?:',result.stdout),(log,result.stdout[-550:])
    return result.stdout
audit_cmd=['lean','--trust=0','-DautoImplicit=false','-DrelaxedAutoImplicit=false','-DwarningAsError=true']
a=run(audit_cmd+[str(pathof(root))],'strict-'+root)
targets=re.findall(r'^#print axioms (\S+)$',pathof(root).read_text(),re.M)
reports=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*$",a,re.M)
assert targets==[n for n,d in reports] and len(targets)==len(set(targets))
approved={'propext','Classical.choice','Quot.sound'}
ds=[frozenset(i.strip() for i in d.split(',') if i.strip()) for _,d in reports]
assert all(d<=approved for d in ds)
print('Public results',len(targets),collections.Counter(ds))
r=run(['leanchecker','-v','StructureCompetition','Audit.AxiomsSymmetric'],'kernel')
assert sorted(re.findall(r'^replaying (\S+)$',r,re.M))==sorted(order)
print('Replay OK',len(order))
for m in order[:-1]:run(audit_cmd+[str(pathof(m))],'strict-'+m)
assert hashes()==current
print('Strict OK',len(order),'unchanged local inputs',digest(current.encode()))
PY
lake env python3 -u independent-check.py
```

</details>

<details>
<summary>从 Lean 模块数据独立比对声明，包含辅助声明</summary>

```bash
cat > CheckDecls.lean <<'LEAN'
import Lean
import Audit.AxiomsSymmetric
open Lean Elab Command
run_cmd do
  let hdr := (← getEnv).header
  for md in hdr.moduleData, mod in hdr.moduleNames do
    if `StructureCompetition |>.isPrefixOf mod then
      for ci in md.constants do
        let n := ci.name
        let ax ← collectAxioms n
        let ok := ax.all fun a => #[`propext,`Classical.choice,`Quot.sound].contains a
        IO.println s!"{mod}|{n}|{ci.isTheorem}|{isPrivateName n}|{n.isInternal}|{n.isImplementationDetail}|{ok}|{ax}"
LEAN
lake env lean --trust=0 -DautoImplicit=false -DrelaxedAutoImplicit=false \
  -DwarningAsError=true CheckDecls.lean > checked-decls.log
python3 - <<'PY'
import re, collections
from pathlib import Path
ds = [s.split('|') for s in Path('checked-decls.log').read_text().splitlines()]
assert len(ds) == 1448 and all(len(d) == 8 and d[6] == 'true' for d in ds)
sym = [d for d in ds if d[0].startswith('StructureCompetition.Symmetric.')]
assert len(sym) == 1108
ts = {d[1] for d in sym if d[2] == 'true' and d[3] == d[4] == 'false'}
src = Path('Audit/AxiomsSymmetric.lean').read_text()
exp = set(re.findall(r'^#print axioms (\S+)$', src, re.M))
assert exp <= ts and len(exp) == 489
assert collections.Counter(s.split('.')[-1] for s in ts - exp) == {
    'eq_1': 39, 'congr_simp': 4, 'ext_iff': 1}
PY
```

</details>

<details>
<summary>附加推论和最小维数实例，仅在独立临时目录中运行</summary>

```bash
cat > Acceptance.lean <<'LEAN'
import StructureCompetition.Symmetric
open scoped Matrix.Norms.Elementwise
open StructureCompetition StructureCompetition.RankOneAtom
namespace Acceptance
variable {𝕜 : Type*} [RCLike 𝕜] {n m k : ℕ}

theorem nested (hm : m ≤ k) :
    Set.range (effMap 𝕜 n m) ⊆ Set.range (effMap 𝕜 n k) := by
  rw [range_effMap_eq_rankLocus, range_effMap_eq_rankLocus]
  exact fun Y h => Nat.le_trans h hm

theorem distinct (h₂ : 2 ≤ m) (hm : m ≤ n) :
    (Set.range (outputs 𝕜 n m)).ncard = m + 1 := by
  obtain ⟨f, hf, he⟩ := output_signature 𝕜 h₂ hm
  have hi : Function.Injective (sigFamily 𝕜 n m) := by
    intro p q h
    obtain ⟨Y, _, hy⟩ := private_signature (𝕜 := 𝕜) p hm
    exact ((hy q).mp (h ▸ (hy p).mpr rfl)).symm
  rw [show outputs 𝕜 n m = sigFamily 𝕜 n m ∘ f from funext he, hf.range_comp,
    Set.ncard_range_of_injective hi, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem sparePath (hn : 2 ≤ n) (hm : n < m) :
    IsPathConnected (robustLocus (effMap 𝕜 n m)) := by
  have : LocallyPathConnectedSpace (Fin m → RankOneAtom 𝕜 n) :=
    (collapse_quotient (𝕜 := 𝕜) (m := m) (show 0 < n by omega)).locallyPathConnectedSpace
  exact (isOpen_robustLocus _).isConnected_iff_isPathConnected.mp (theorem1_spare hn hm).1

theorem stableAttainment (hn : 2 ≤ n) {K : Set (HermMat 𝕜 n)} (hK : IsCompact K)
    (hne : K.Nonempty) (j : ℕ) (hj : 1 ≤ j) :
    W_R (effMap 𝕜 n m ∘ universalProj (effMap 𝕜 n m)) K j =
      W_inf_target (effMap 𝕜 n m) K := by
  let inst := (stableCore_component 𝕜 hn m).1
  exact ((@universal_attains _ _ _ _ (effMap 𝕜 n m) _ hK hne inst).1 j hj).trans
    (stable_menu_eq_adaptive hn K j hj)

example : Nat.card (ConnectedComponents (robustLocus (effMap ℝ 2 2))) = 4 :=
  component_count ℝ (m := 2) le_rfl le_rfl
example : Nat.card (ConnectedComponents (robustLocus (rawMap (𝕜 := ℂ) (n := 2) (m := 2)))) = 1 :=
  raw_square_complex_component_count (by decide)
example : Nat.card (ConnectedComponents (robustLocus (rawMap (𝕜 := ℝ) (n := 2) (m := 2)))) = 2 :=
  raw_square_real_component_count (by decide)
example : IsPathConnected (robustLocus (effMap ℂ 2 3)) := sparePath le_rfl (by decide)
example : (Set.range (outputs ℝ 2 2)).ncard = 3 := distinct le_rfl le_rfl

#print axioms nested
#print axioms distinct
#print axioms sparePath
#print axioms stableAttainment
end Acceptance
LEAN
lake env lean --trust=0 -DautoImplicit=false -DrelaxedAutoImplicit=false \
  -DwarningAsError=true Acceptance.lean
```

</details>
