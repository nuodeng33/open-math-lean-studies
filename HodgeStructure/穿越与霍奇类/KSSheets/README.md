# 每一张平移支撑上的复合与局部上同调

沿用第 611 份的两组秩二核、每侧十二枚箭头、六种交叉图表和八组二步比较。`KSStalk.all` 的结论同时包含以下事实。

* 一枚箭头在一个固定图表里选一次。在每个参与的交叉图表中，保留全部法向平移标签和 Čech 次数后，该选择仍唯一决定它的四项表。
* 从这组共同选择出发，左侧按原方向、右侧按系数对偶反方向，每一组二步比较都在实际平移架上逐槽做复合。两路同类且不为边界。
* 在每个覆盖点的全纯芽上，两种二步乘积的最高系数有相同的支撑限制。任意复线性读出作用于它们的差都给出边界。两条路均存在检测出非边界的读出，当且仅当该点在相应的双支撑上。
* 两式和四式 Koszul 分辨逐张取直和或逐张取乘积，在芽上有显式链同伦等价。这里乘积使用同一个邻域上的函数族。

## 同一枚箭头的所有平移

记 $V=\mathbb C^8$，$\Delta$ 为覆盖的全格，$b$ 标记一个法向坐标对。记 $q_b:\Delta\to\mathbb Z^4$ 为法向投影，$\iota_b$ 为所选的分裂，$\pi_b=1-\iota_bq_b$。写 $U(a,z)$ 为从 $z$ 到 $z+a$ 的丛乘子。对一个已选一次表 $\alpha$、一组齐次格顶点 $s$、一张法向标签 $m$，令
$$
\alpha_{i,m}(s,z)=
 U(\iota_b m,z-\iota_b m)\,\alpha_i(s,z-\iota_b m).
$$
公式中格元在加到覆盖点上时按原格嵌入解释。`KSSheet.descends` 证明将 $s$ 逐个平移 $a$ 并作用 $U(a,z)$，结果就是在 $z+a$ 读取 $m+q_b(a)$。`KSSheet.valid` 验算此时的闭条件，法参数中含全部格偏移。

比较两枚箭头时，记 $Q$ 为从交叉图表到原箭头图表的整换元。双支撑的两枚法向标签一起记作 $M$。将整张 $M$ 移回中心后还需作用 $\pi_b Q(M,0)$。这一步决定其余坐标及所有格顶点如何变化。`KSSheet.literal` 在任意点验证逐项等式，`KSPaths.determined` 证明若所有平移标签上的实际读数给定，则整个交叉图表中的一次表唯一。

`KSPush.leftVerified` 和 `rightVerified` 对全部点与全部格顶点，分别把二步组合写成 KSCup 的带号复合 `KSDg.full`。右端的输入用上式 $\alpha_{i,m}$，与交叉图表的坐标和丛乘子在等式中逐一对应。`KSPaths.paired`、`dualPaired` 给出两种次序下的类比较。

## 乘积芽与直和芽

取任意覆盖点 $p$，改以 $z=0$ 为中心。对任意指标集 $J$，定义
$$
 R_J=\{\operatorname{germ}_0(f):\
 \exists U\ni 0,\ \forall j\in J,\ f_j\text{ 在 }U\text{ 上全纯}\}.
$$
这里的芽等价取两族在某个共同邻域上同时相等。`KSUniform.uniform` 用实光滑及复可微写出全纯条件。`KSSummand.direct` 进一步要求在某个共同邻域上仅有限多个指标可非零，`KSSummand.directSum` 将所得子模的加法群识别为各单芽的有限支撑直和。论证不交换无限乘积和取芽。

单支撑用 $J=\mathbb Z^4$，双支撑用 $J=\mathbb Z^4\times\mathbb Z^4$。令 $S_p$ 为经过 $p$ 的指标集，它至多含一元。`KSUniform.nearby` 找到同一邻域，使得对全部指标，每个在 $p$ 处非零的法方程在该邻域上都不为零。这一步使用真实格与局部坐标。于是取非零坐标的倒数并在其他位置置零，得到
$$
             \sum_i f_i a_i=1-e_{S_p}\quad\text{于 }R_J ,
$$
其中 $e_S$ 是指标集的特征幂等元。`oneInverse` 与 `twoInverse` 分别给出两式和四式的等式。

`KSHomotopy.oneStep` 和 `twoStep` 以 $a_i$ 构造降一次的同伦 $h$，满足
$$
    Dh+hD=1-e_{S_p}.
$$
`KSSummand.single`、`paired` 在直和与乘积方向均验证了复合与恒等链同伦，适用于任意 $R_J$ 模。`KSActive.singleExact`、`pairedExact` 再在剩下的一张上调用正则序列和全纯除法。标量闭元是边界当且仅当其顶槽在全部实际支撑上局部为零。`KSActive.nonzeroSingle` 和 `nonzeroPair` 给出反向存在性。

## 局部检出和范围

`KSStalk.forwards`、`reversed` 将统一的乘积芽判据直接应用于所有二步复合的顶槽。`KSStalk.complete` 对一次箭头也检查这件事。对于双支撑和单支撑之间的箭头，一次检查看的是被去掉或加上的法坐标对，另一对作为旁因子保留。`leftInverse`、`rightInverse` 对进入和离开全支撑的系数映射分别给出分裂公式。

上述结果在覆盖上的具体 Čech–Koszul 复形和作用在所有平移标签上的全纯芽中成立。把这些局部同伦与全局复合送入复环面上的导出 Hom、证明该比较保乘法，以及将反向系数对偶识别为导出对偶，仍须补齐。这里也未形式化 Fourier 变换、稳定丛与代数化的完整几何构造。

## 复核

在本目录运行

```console
python -B verify.py --packages /path/to/.lake/packages
```

依赖同级 Nine、KSFull、KSSpectral、KSMotion、KSEnergy、KSTorus、KSTheta、KSSigma、KSOuter、KSHeight、KSTower、KSTag、KSLocal、KSJoint、KSCover 和 KSCup。Lean 4.37.1，逐项 `-j1 --trust=0 -DwarningAsError=true` 重编 538 个本地模块，检查 353 个声明的公理在标准三公理内，核验 428 条证明路径和本地导入闭包，最后 `leanchecker --fresh KSFullSheetsAudit`。
