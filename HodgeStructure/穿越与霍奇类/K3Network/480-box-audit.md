# Box 六模块。由每次悬挂的两项固定迹恢复整读数

配合 [471](./471-signed-suspension.md)、[472](./472-no-extra-loss.md)。这里形式化每一步两个字符的递推、带有 $2^{|S|}$ 系数的整表、非平凡反射后的反演及有限表次数下界。起点是手证中的**单步**等变 $G_0$ 分解读数，未输入整张 Fourier 表或所有角色系数相等的结论。

## 一　单步输入及反演

在 [BoxGen](./BoxGen.lean) 中，$S:\mathbf Z\to\mathrm{Prop}$ 表某个底层允许集。几何应用取 $z\in I_0$。`Transfer` 的 $D_b$ 为每次悬挂所用的类集合，$L$ 是各元素的有理固定读数。零层须有每类的一个整读数属于 $S$。从 $b+1$ 层任一 $M$ 可以找到 $b$ 层同两份 $u,v$，使对一切旧号 $g$ 有
$$
 \begin{aligned}
     L(M,0g)&=L(u,g)+L(v,g),\\
     L(M,1g)&=2\big(L(u,g)-L(v,g)\big).
 \end{aligned}
$$
这由 471 第二、三节只消去新加的 $x$ 得到。新一对在保留时读原方向，因 $x=0$ 的推前在旧固定面再加一份悬挂。翻号时双坐标 Koszul 给二，新字符另给负。对一般含高维项的虚类，下段说明这个单步公式。

具体可取 $D_b$ 为全仿射模型的等变 $G_0$，参与测试的局部类已按 471 延拓。取新 $x=0$ 的分解后，底的等变类上新增对合平凡作用，分正负特征得 $u,v$。新 $x$ 未被置零时，先取旧固定再沿新 $x=0$ 推前，与倒序相同，因为此推前是给模加自由的 $y$ 并使 $x$ 为零，旧 Koszul 及正负投影都与之交换。原来的 $u,v$ 自身再用 471 式 (2) 写到底，表明在旧固定面上二者均由自由项和悬挂的底层项组成。因此多悬挂一次对读数的作用可只用底层检验，秩项给零，除子项取锥，更低项仍不读。这就给出所需单步输入，不要求所有凝聚层的读数本来已整。

[BoxCore](./BoxCore.lean) 定义二元字、乘积号、逐字求和及固定表
$$
                  F_g=2^{|g|}\sum_p(-1)^{g\cdot p}v_p .
$$
`realize` 从上述单步输入构成整张表，所有 $v_p$ 属于 $S$。再由 [BoxInv](./BoxInv.lean)，若非单位处皆零，则两张低一层的表亦有这一性质，且各自首项相同。逐步得到 $F_0=2^b v_p$ 对任一 $p$ 成立。

## 二　取向及价格

[BoxCharge](./BoxCharge.lean) `Reflects` 输入为某集合上的反射不动元及一份在反射下变号的读数。它在 472 的几何来源是固定面双 Koszul 第二页保下来的类与单槽反射。恒等号读数由 W1718 的全部 $b+1$ 位自由选号各给一份 $\nu$，先相容取向。于是得到 $2\nu\in I_0$。

[BoxPrice](./BoxPrice.lean) `KSBox.price` 取局部次数及中心符号的任意表。总数 $d$ 与带号和 $\nu$ 在内部计算。若非零，且有 [normal 423](../PeriodTest/423-even-degree.md) 的底层约束
$$
                     4m\mid 2((2j+2)m+1)z\quad(z\in I_0),
$$
则同时得到 $2\nu\in I_0,\ m\mid \nu,\ m\le d$，并且若 $d\le m$ 则正取等。上界所用正向代数公式另见 [470](./470-segre-audit.md)。这里没把 $G_0$ 及其几何推前、导出交、三维整数像和双盖几何写进 Lean，也未声称真实 K3 已达同样的分离条件。

## 三　已核验

Lean 4.37.1、mathlib 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf。运行 [box-replay.py](./box-replay.py)，依赖库为已编的固定版本，脚本中对各个提交有检查，使用保留断言的 Python。

```text
python -B box-replay.py --packages PATH/TO/.lake/packages
```

隔离目录内按 `--trust=0 -j1 -M 3200 -DwarningAsError=true` 重编六个模块，[BoxAudit](./BoxAudit.lean) 共查三十三个声明，公理仅使用标准三项范围。[BOX-PATHS](./BOX-PATHS.txt) 在独立观察脚本中检查主入口到其它十六条定理的实际证明依赖。六模块逐一回放及 `leanchecker --fresh BoxAudit` 已通过，记录见 [BOX-VERIFIED](./BOX-VERIFIED.txt)。
