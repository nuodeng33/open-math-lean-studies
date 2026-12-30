# 同一组十二枚一次箭头及其 Čech 杯积

第 611 份取两枚秩二核，在各自的商面四次积上排列相同的八个顶点。每侧有两枚从双交叉到单支撑的箭头、四枚进入全支撑的箭头、四枚离开全支撑的箭头、两枚到双交叉的箭头。这里每侧先选定这十二枚箭头，再同时做全部八组二步比较。

## 一枚箭头的有限条件

在有两枚法参数 $l,r$ 的支撑上，取整函数系数，作用 $T_u$ 含实际丛的格乘子和自变量平移。一次箭头的未移位 Čech–Koszul 表由四项组成
$$
 A,\qquad B(u),\qquad C(u),\qquad D(u,v).
$$
它们的 Čech 次数依次为 $0,1,1,2$。写 $\delta$ 为群上同调的交错微分，所需等式为
$$
 lB+rC=-\delta A,\qquad -rD=\delta B,\qquad lD=\delta C,\qquad \delta D=0 .
$$
`KSUnary.Pair.criterion` 证明，第一式有解已经足够。正则对先给中间两式的共用解，最后一式由 $l$ 单射保证。`KSCob.exactness` 证明这个表为边界当且仅当 $A$ 落在 $(l,r)$。所以可以对整个支撑上的正确系数任意选取整函数提升，换了提升也不改变这个复形中的类。

## 乘积确实来自两份闭元

用齐次格元组书写群上同调。取两项的 Čech 次数 $p,q$，相应的 Koszul 次数为 $2-p,2-q$。若 $W$ 是随架相容的双线性配对，杯积读出
$$
 (-1)^{pq}\,W\bigl(F(a_0,\ldots,a_p),G(a_p,\ldots,a_{p+q})\bigr).
$$
`KSUnary.leibniz` 验证 Alexander–Whitney 乘积上的交错微分法则，`Coupling.closed` 逐槽验算两个垂直微分和水平微分之和为零。若第一枚箭头使用的是第二对法参数，还需交换两个 Koszul 因子并保留分次符号。`Cochain.swap` 给出相应链映射，最高槽交换的符号为正。

在实际矩阵空间上，$W$ 取线性映射的作用或复合。`KSArrow` 将两个一次闭元的杯积送入 KSCover 的完整格群复形，最高槽正好是原来两条路的矩阵系数。两路差为边界，两路本身均不为边界。

## 共用一组输入

每条箭头在一份单支撑图表中只构造一次。`KSSingle` 允许与支撑相切的全部格平移。`KSCob.torsor` 核对这一子群恰好给出同一单支撑点的所有相互提升。去掉该法向格分量给出到这一子群的投影。

`KSSingle.transferAction` 验证任意两份交叉图表间的整坐标转换同时作用在覆盖点和格元上。`measuredMove` 把变化后的矩阵架逐行对齐。`Pull.apply` 将原来的四项全部限制到二步比较的格元组上，未重新解任何一次方程。两条共用一枚箭头的二步路线因此使用同一组初始数据。

`KSSingle.twoSides` 给出两侧各十二枚输入的同时选择。`KSCob.all` 进一步允许任意这样的选择，证明所有一次表非零、任意两种选择只差边界，所有杯积满足八组所需的带号相消。`KSReceipt.complete` 在实际连通成分的同一交点上读出指定乘积的值和原点处真实反演，保留 KSTag 权重的严格负和。

## 反向读出

`KSTurn` 在系数丛上直接对偶化。中间箭头取对偶线性映射，余评价按双对偶自然映射处理，评价转回向量。两个箭头的顺序也调换，重新计算杯积。两种次序的杯积代表不要求逐项相等。`KSTurn.actual` 对同一对输入表，左侧沿原方向、右侧沿对偶反方向，分别得到相同的非零类和带号相消。

## 移位后每一个槽的复合

每个单支撑分辨的四个槽取次数 $-1,0,0,1$，双支撑取两因子的总次数。对单支撑四元组 $u=(u_0,u_1,u_2,u_3)$，普通限制箭头按行输出 $u_i$。反向箭头先用 $(u_3,u_2,-u_1,u_0)$ 同输入配对。`KSOperator.remove` 和 `KSOperator.adjoin` 对另一法因子保留恒等，同时补入移位产生的符号。`KSCell.one`、`source`、`target` 分别在实际图表中验算这一变换保持一次表的闭条件。

若先走的箭头垂直次数、水平次数分别为 $u,p$，第二枚为 $v,q$，采用总微分 $d_{\rm Hom}+(-1)^u\delta$。对齐次格序列 $s$ 在第 $p$ 个顶点分开，复合取
$$
   (-1)^{(u+p)q}\,G(s_p,\ldots,s_{p+q})\circ F(s_0,\ldots,s_p).
$$
`KSDg.verticalD`、`horizontalD`、`assoc` 核准两个微分的乘积法则与结合性，指数只使用奇偶。两枚一次箭头时 $u+p=1$，符号为 $(-1)^q$。它和前面压缩到两因子 Koszul 表中的 $(-1)^{pq}$ 不同。

`KSDg.full` 对第一个水平次数 $p=0,1,2$ 求和。`KSDg.all` 对两份图、全部二步路线、任意水平次数、格序列、平移标签和覆盖点，验证该带号复合与早先压缩表在变换后的逐项相等。它也同时给出压缩表的相消、非零与选择无关性。

## 范围

这是显式解析覆盖上 Čech–Koszul 复形中的乘积。还需把这些复形同环面的导出 Hom 比较，核对上述逐项复合下降至环面上的 Yoneda 复合，并核对上述系数对偶在推前移位后确为导出对偶，再将两侧外张量输入后续变换。当前不据此宣布代数丛构造或霍奇猜想完成。

## 复核

在本目录运行

```console
python -B verify.py --packages /path/to/.lake/packages
```

依赖同级 Nine、KSFull、KSSpectral、KSMotion、KSEnergy、KSTorus、KSTheta、KSSigma、KSOuter、KSHeight、KSTower、KSTag、KSLocal、KSJoint 和 KSCover。Lean 4.37.1，逐项 `-j1 --trust=0 -DwarningAsError=true` 重编 476 个本地模块，检查 432 个声明的公理在标准三公理内，核验 544 条证明路径和本地导入闭包，最后 `leanchecker --fresh KSFullCupAudit`。
