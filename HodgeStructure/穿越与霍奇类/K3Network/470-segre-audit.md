# Seg 十模块。四槽单位解与 Segre 分解的 Lean 核验

手证见 [465](./465-norm-power.md)、[466](./466-segre-norm.md) 和 [normal 423](../PeriodTest/423-even-degree.md)。本组把所选根到两次改对的整张表、更换 Segre 坐标的正负因子及末端整除分别落实。其余几何输入仍由手证提供。

## 一　从首一方程所选的根到实际表

[SegMain](./SegMain.lean) 的 `KSSegre.oriented` 取任意交换环 $R,K$ 及环同态 $f:R\to K$。在几何上可取 $R$ 为已加入根的有限半局部环，$K$ 为该环在全体中央点的剩余域之积，$f$ 为同时求值。在应用中 $M\ge1$ 为手证的次数，入口用 Lean 的自然数 $m=M-1$。参数对应
$$
   X=D+k,\quad Y=D-k,\quad D=\delta,\quad l=\lambda,\quad c=X^b,\quad
   g=\mathrm{cOne},\quad h=\mathrm{cTwo}.
$$
后两项是 $(1+ku+v)^M$ 在 $v^2=(1+Xu)(1-Yu)$ 时的两份系数。[SegCore](./SegCore.lean) 证明幂递推的范数及代入式，[SegHom](./SegHom.lean) 按 $XY$ 齐次化。

记 $\Delta=XY(Y+a)(X-a)$。`kernel` 是 $(XY+ka+\sqrt\Delta)^M$ 的 $\sqrt\Delta$ 系数 $H_M$。`base` 正是 465 的 $G$，即
$$
                  c^2((lD^M)^2-2l\Delta H_M-\Delta a^{2M}).
$$
[SegDiv](./SegDiv.lean) 直接证明两个 $a$ 值下之差被参数差整除。[SegEval](./SegEval.lean) 输入 $i^2=-1,\ clg=i u^M$，得首次平方和整个环上的整除修正，未限于约化点。

再用 $fX=fY=fa=fk=fl=0$，得到 [SegPair](./SegPair.lean) 中的 `Table`。即存在 $r_1,\ldots,r_4,s$ 满足
$$
     Xr_1+(a-X)r_2+(-a-Y)r_3+Yr_4=0,\qquad
             s^2=(1+G)r_1r_2r_3r_4,
$$
且每个 $f(r_j)=2^{2m}$，$f(s)=2^{4m}$。这些值在复剩余域中皆非零，故五项全为单位。按 $r_j$ 除以 $2^{2m}$、$s$ 除以 $2^{4m}$ 即成中央全一的解。在更多位置时 $Y$ 是余下各项总和，将 $r_4$ 同给各位置，余下项数为奇数，根再乘相应的 $r_4$ 幂即可。推广这一步在手证中进行。

## 二　两条因子及最低次数

[SegFact](./SegFact.lean)、[SegMap](./SegMap.lean) 的 `KSSegre.segre` 对特征零域，在 $XY(AB)(CD)\ne0$ 的坐标开部上证明 466 的两因子乘积等于 $G$。这里 $D$ 是第四个 Segre 坐标，$X,Y$ 是 `leftSq, rightSq`，$a=ABCD$。`signed` 确定 $\sqrt\Delta$ 的符号。齐次式在稠密开部的等式延到全体和各因子的不可约性另由手证给出。

[SegPrice](./SegPrice.lean) 的 `KSSegre.price` 同时产出正向解及 $d=M$。此处 $d$ 是所选根的扩域次数，需输入 $0<d\le M$ 及
$$
  \text{表存在}\quad\Longrightarrow\quad
                    4M\mid 2\big((2j+2)M+1\big)(2d).
$$
后一输入来自四槽 $b=(2j+1)M-1$ 的 normal 421–423，经中央全一及双倍带号次数给出。`crossing` 单独给任意整数读数的绝对值 $C$ 从相同输入去掉系数至 $2M\mid C$。首一化、次数上界、根延拓的正规化、取迹、曲线不可约及四盖几何、Chow 和霍奇实现都没有在这份 Lean 包中验证。

## 三　已执行的验证

Lean 4.37.1 及脚本所列依赖版本，命令为

```text
python -B seg-replay.py --packages PATH/TO/.lake/packages
```

在其它位置把参数改为已编译且版本匹配的 Lake packages 路径。用正常 Python，保留断言。脚本 [seg-replay.py](./seg-replay.py) 在隔离临时目录按源重新编十个模块，`--trust=0 -j1 -M 3200 -DwarningAsError=true`。[SegAudit](./SegAudit.lean) 逐条列 49 个声明，仅使用标准三公理范围。检查 [SEG-PATHS](./SEG-PATHS.txt) 对应的 33 条实际证明依赖，从 `price`、`segre` 到其余定理。十模块逐一回放和 `leanchecker --fresh SegAudit` 均通过，记录见 [SEG-VERIFIED](./SEG-VERIFIED.txt)。没有重编 mathlib。
