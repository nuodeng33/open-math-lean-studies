# 两次换法向与四个有理反射

[主端点 `KSFull.localToMarked`](./KSFullAnchor.lean) 联系第 613、614、615 份的中心极化、任意周期、旋量共轭与真实四次张量。层次限于有限维代数和实拓扑。所有构造都在实际九轴和三十二维模上实例化。几何上从稳定丛得到可移动的联络仍需手证。

## 从几何局部到标记周期

记 $p=e_0,q=e_1$，$h$ 是第三个标准正向。给定任意 $\delta>0$，可取 $t>0$，令

$$
\alpha=\frac{1+3t^2}{1-3t^2}>0,\qquad
\varepsilon=\frac{2t}{1+3t^2}\in(0,\delta),\qquad
a=\alpha\big(h+\varepsilon(e_5+e_6-e_7)\big).
$$

$a$ 为单位正向且垂直 $p,q$。$P(a)$ 恰等于第 613 份的偏移极化乘 $\alpha$。中心复结构与原来的 $J$ 一致。见 [中心计算](./KSFullAnchor.lean)。

讨论邻近 $(p,q)$ 的正交单位二标架 $(x,y)$。此前第 615 份用七个独立的法向和十四个实参数取得开片。以下给出另一条路。

1. 先把中心标架在固定正三面 $\langle p,q,a\rangle$ 内循环排列为 $(q,a,p)$，取前两向为周期，第三向为法向。
2. 第一次改法向，将 $p$ 换为 $n=x-\langle a,x\rangle a-\langle q,x\rangle q$。在第一张正三面内转到 $(a,z,u)$，其中 $z=x-\langle a,x\rangle a$，$u=(1-\langle a,x\rangle^2)q-\langle q,x\rangle z$。
3. 第二次改法向，把 $u$ 换为 $v=(1-\langle x,a\rangle^2)y-\langle y,a\rangle(a-\langle x,a\rangle x)$。在第二张正三面内转到 $(x,y,r)$，$r=a-\langle x,a\rangle x-\langle y,a\rangle y$。

[交叉项计算](./KSFullNormals.lean) 和 [定向矩阵](./KSFullOriented.lean) 证明四份三标架逐一正交、每个向量平方严格正。在第一张三面从 $(q,a,n)$ 到 $(a,z,u)$，在第二张从 $(x,y,r)$ 到 $(a,z,v)$，两次换基行列式均为 $1-\langle a,x\rangle^2>0$。按单位化理解这些射线，即可在相应定向正三面内旋转。[`openTurns`](./KSFullTurns.lean) 证明五元组 $(n,u,v,r,z)$ 可同时控制在 $(p,q,q,a,p)$ 的任意小邻域。于是两次改法向的偏移均可任意小，且所得标架覆盖整个局部开片。

用于联络时，第一次变化发生在固定周期，第二次发生在第一步的可变周期上。需要允许参数依赖的 Hermitian–Einstein 局部解，不能把逐点存在的邻域等同于一个共同邻域。这一步没有在本目录中形式化。

## 一次覆盖全部标记

用 $s_b x=x-2\langle b,x\rangle b/\langle b,b\rangle$。若 $x,p$ 为单位正向且 $x+p$ 非迷向，则 $s_p s_{x+p}$ 把 $x$ 送到 $p$。若 $x+p$ 迷向，则 $x-p$ 的平方为四，可改用 $s_qs_{x-p}$。第二次对已经变换后的 $y$ 与 $q$ 作同样处理，必要时用 $h$ 补足奇偶数。后两枚反射保持 $p$。[两两对齐](./KSFullReflection.lean) 与 [四步对齐](./KSFullOrbit.lean) 不需要假定标架一般。由 [连续性和有理坐标稠密性](./KSFullDense.lean)，四枚反射的法向可同时改成有理向量，仍使目标进入任意指定开片。该结论适用于任意有限指标，包括非定号空间。

令 $G=E(b_4)E(b_3)E(b_2)E(b_1)$，$N=\prod_i\langle b_i,b_i\rangle$。[`intertwine`](./KSFullCovariant.lean) 给出复结构的共轭，[`scaleCombination`](./KSFullConformal.lean) 用每个二式的系数和完整四式的任意四元求值证明四次缩放公式。代入 [原始行积分输出](../KSFull/KSFullTransform.lean) 后，[有理化计算](./KSFullRationalMove.lean) 与 [周期主结论](./KSFullReach.lean) 给出

$$
G\in\mathrm{GL}_{32}(\mathbb Q),\qquad
GJ_{\rm given}=J_{\rm near}G,\qquad
z(G^t u,G^t v,G^t w,G^t x)=N^2 z(u,v,w,x),\qquad N\ne 0.
$$

原有理法向也随变换一同移动，保持平方 $d$ 和正交性。只在 $d>0$ 时使用极化解释。这里没有借助复旋群上的归一化或某个标量的开平方。四次张量及其具体缩放直接在有理数上核验。

从该结果到代数性，需要真实稳定丛、Hermitian–Einstein 与超全纯转移、GAGA、以及有理一次 Hodge 同构的等源实现。此处没有将这些命题当作 Lean 公理。

## 检查

在本目录运行

```text
python -B verify.py --packages /path/to/.lake/packages
```

默认使用同级目录 `../Nine`、`../KSFull`、`../KSSpectral`，可用 `--nine`、`--packet`、`--spectral` 分别替换。Lean 4.37.1 从空临时目录使用 `--trust=0 -j1 -DwarningAsError=true` 重编 68 个本地模块。审计 88 条声明的公理，检验 45 条证明路径与全部 68 个本地模块的入口导入闭包，最后调用 `leanchecker --fresh KSFullMotionAudit`。
