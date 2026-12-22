# 第五章十四门起上界的独立复现

**第四关通过。** 冻结研究稿 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 下 [KHAN-SIEVE](../../MultiplicationBudget/general-degree/KHAN-SIEVE.md) 第 1–2 节，经 `git show` 输出字节的 SHA-256 为 `f0139bb17fb60f9062f238195cbec0d2eea7ec5228e6782f44d63064677a8bf6`。复现对象为 [KhanBounds](../KhanBounds/README.zh.md) 的 17 个模块和校验器。

主结论是任意 \(m\ge14,\ r\ge m(m-1)\) 时，至多 \(m\) 门、恰好 \(r\) 次的实系数输出及其同次闭包上，有一个共同的非零有理多项式恒等式。因而 \(d(m)\le D(m)<m(m-1)\)。同次闭包内部为空。对每个系数代数独立的实向量，首项非零且到可达集有严格正距离，另证明存在同次严格分离目标。距离正数依赖目标。中间乘积可高于目标次数。原稿第 3–4 节十至十三门的连续两门节省和整数筛尚未由本包给出。

## 重建

在独立临时目录复制源和校验器，核对并复用 `Legacy4371/verify.py` 已核验核心，令 `CORE` 指向该目录。以空目录为起点执行

```bash
export LEAN_NUM_THREADS=1
python3 -IB KhanBounds/check.py --core-build "$CORE" --build-dir "$PWD/checked" \
  --report "$PWD/records.json" --replay-lock "$PWD/local-replay.lock"
```

全程只在私有目录生成记录，未传 `--record`。固定 Lean 4.37.1 提交 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib 提交 `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。实际编译名和 `leanchecker -v` 重放名按多重集核对相同，含 11 个 `Connections`、24 个 `BudgetAsymptotics`、43 个 `TaperedConstruction`、29 个 `ReverseBounds` 及 17 个 `KhanBounds`，合计 124 项。逐个模块采用 `--trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false`。结束后复查源文件与工作树字节相同。

|核验对象|SHA-256|
|---|---|
|17 个源及校验器的文件名到摘要映射|`90a989bd62fc95e4fb1cd09281985165e05552e3e68223041795458a4e2f472f`|
|107 个上游模块名到摘要映射|`fc1ccc54b6c8245aa36c8d9aad2f3c4cb0f274f85a446c8e458ff9a01278ff8b`|
|`AUDIT.json`|`65e9744ca5a5ca7534aeb95302690072ac26c64341a99dd8ea20ff779abced58`|
|`DECLARATIONS.tsv`|`db0be15b180431fb05f0057d6cfae90b39c884430be7e1f623a2c4e406eee8fa`|
|复现端 `records.json`|`178f62bc4f90047150294ba816209cd0b7269b21cfbacdd207927c0a3e46af9a`|

映射按键排序后用无空格紧凑 JSON。逐一核对具名证明的行号、直接本地依赖和公理。局部 288 个常量均互异，含 223 条定理和 64 条具名证明。`collectAxioms` 与 `#print axioms` 核对后，250 条仅用三个标准公理，19 条仅 `propext` 和 `Quot.sound`，17 条无公理，2 条仅 `propext`。

## 证明及独立算术

1. `noIdentity_lt` 对原模型调用 `point_of_noIdentity`。此处只用自动次数上限 \(2^m\)，正次数因子去常数和首一化保持增广子空间。`Choice` 允许旧行抵消，严格降次时 \(a+b\) 必为旧枢轴。对两个有序方向分别扣除强制坐标，再与缺位计数节省取最大值。这几项没有彼此重复扣减。
2. `Budget` 在 \(n\) 个有效门之后要求域生成元数加总节省 \(e\) 和 \(n\) 至多为 \(n^2\)。再读出至多 \(n+2\) 个系数，从而 \(r\le n^2+1\)。若 \(m=n+1,\ r\ge n^2+n,\ n\ge13\)，少一个有效门就矛盾。`Last` 要求同一次末门同时满足两个方向的取余计数与综合节省。记 \(h_D(a)=\#\{d\in D:d>a\}\)。主证明实际使用
   \[
     a\le r,\qquad r+e+h_D(a)+h_D(r-a)\le n^2+2n+2 .
   \]
   其中 \(a>r\) 被另行排除。扣掉读出中的一个方向是把该方向吸收入另一个因子的常数项。
3. 以整数递推 \(\tau(0)=2,\ \tau(1)=3,\ \tau(u+2)=2\tau(u)\)，即 \(\tau=2\Lambda\)。`seeds_checked` 是内核判定 `decide +kernel`。附录另以整数枚举真实采用的 `Choice`、`fee` 和 `cutoff`，不调用原稿脚本。前三步共 9 条候选路径。对应顶三行与最小累积节省如下。

|顶三行|路径数|本记录的最小 \(e\)|原稿表下界|
|---|---:|---:|---:|
|8,4,2|1|2|2|
|6,4,2|1|3|3|
|5,4,2|1|4|4|
|6,3,2|1|4|4|
|5,3,2|1|5|5|
|4,3,2|4|5|6|

最后一行有一处**中间计数差异**。先生成 \(2,4\)，再用 \(2+1\) 补 3 时，原稿将整个空间改用标准单项式基，连先前保留的一项参数也省掉。`fee` 只累计逐步能保证的节省，在该路径得到 5。Lean 需要的是 \(\tau(8-e)\le2x\)，这一行即 \(6\le8\)，故结论成立。原稿在相同次数的重复乘积上另有排除条件，程序的候选集合可以更宽。本次确认的是所用增长不等式与主命题，原表最后一格的更强计数未由这条递推给出。

4. `Track.good` 取 \(x\) 为不超过 \(r\) 的最大枢轴，另取 \(y<x\) 满足 \(2y\ge x\)。对非负整数 \(u\) 满足 \(u+e+2h_D(r)\le2n+2\) 时有 \(\tau(u)\le2x\)。故无须在不满足该界的前缀上解释负索引。末门计数保证 \(u=2n+2-e-2h_D(r)\ge n\)，并给出 \(r\le n^2+u\)。当 \(u=n\) 时 \(2x>r\) 可再省 1，当 \(u=n+1\) 时 \(x+y>r\) 可再省 2，均矛盾。若 \(u\ge n+2\) 则 \(x>n^2+u\ge r\)。附录逐整数检查 \(13\le n\le4096\) 的三个严格阈值和相邻增长率，超出这一范围仍由 Lean 归纳覆盖。

## 独立复算源码

`check_seeds.py` 含末尾换行的 SHA-256 为 `a6e1995f6e2cc2f9063e5f8517059592c21a487d14e8fbb15bbd4bcee031c094`。

```python
from collections import defaultdict
seen=defaultdict(list)
def fee(D,a,b,z):
    rank=lambda x:sum(d>x for d in D)
    forced=lambda x,y:sum(0<d<y and z<x+d and x+d not in D for d in D)
    top=z==a+b and a-1 not in D and b-1 not in D and max(D)+1<z
    gaps=len(set(range(z-int(top)))-D)
    return max(rank(a)+rank(b)+max(forced(a,b),forced(b,a)),2*(len(D)-2)-gaps)
def thr(k):
    return (3 if k%2 else 2) << (k//2)
def seeds(D,e,path):
    if len(path)==3:
        x,y,t=sorted(D,reverse=True)[:3]
        assert x<=2*y and thr(max(0,8-e))<=2*x
        seen[x,y,t].append((e,path))
        return
    for a in D:
        for b in D:
            if not 0<b<=a: continue
            for z in ({a+b} if a+b not in D else set(range(a+b))-D):
                seeds(D|{z},e+fee(D,a,b,z),path+[(a,b,z)])
seeds({0,1},0,[])
print(sum(map(len,seen.values())))
for xyz,v in sorted(seen.items(),reverse=True):
    print(xyz,len(v),min(v))
for n in range(13,4097):
    assert n*n+n<thr(n)
    assert 4*(n*n+n+1)<3*thr(n+1)
    assert 2*(n*n+n+2)<thr(n+2)
    assert 4*thr(n)<=3*thr(n+1)
print("arithmetic done")
```
