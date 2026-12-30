# 两个支撑之间的 Koszul 乘积和覆盖下降

本包核验第 611 份第 2、3 节的局部代数与一个可带高阶粘合项的下降定理。入口为 `KSFullLegs.lean`，从头引入了整个证明。全程在交换环上计算，最后有一份八变量多项式环上的实例。

## 先看命题的范围

- 对任意正秩，交叉点上两条带相反号的路各自非零，合起来为零。反演在二挠点可以非平凡。
- 在指定的过滤总复形中，上述系数给出同一个非零类只需要检验第一重叠上的相容性。所有更高重叠上的校正项由证明构造。
- 对任意次重复的同一个仿射坐标片，Lean 已直接构造总微分及八组两路的同调类。叠加法理想中的任意局部扰动仍成立。
- 原文的复解析环面尚须提供局部平凡化、余法行列式刚性化、分辨率与目标层上导出 Hom 的比较、覆盖及其粘合数据。重复同一坐标片的实例没有提供一般阿贝尔簇的全局覆盖。本包也未构造第 611 份的稳定丛、第 613 份的 Fourier–Mukai 变换或代数循环。

## 四组中间乘积与四组端部乘积

`KSLocal.Chart.transverseCoordinates` 用整系数写出所有六种二支撑相交的坐标变换和逆变换，底群可带挠。四个行坐标为 $x,w,a,b$，两份满支撑次序分别为 $(x,w,a,b)$ 和 $(c,d,y,z)$。第二份只改变输入的配对位置，输出的配对位置保持。`KSFullInvolution` 与 `KSFullCrossing` 把反演写作 $\theta_t:U_{-t}\to U_t$，仅要求 $\theta_t\theta_{-t}=1$。在相应交集上，两条中间乘积的同一系数分别为

| 输入与输出 | 共同系数 |
| --- | --- |
| 1 到 2 | $F\theta_w$ |
| 1 到 3 | $\theta_wF$ |
| 4 到 2 或 3 | $G$ |

以上复合没有额外的秩因子。`sourceEq` 和 `targetEq` 分别处理源端与末端，每端有两张满支撑。`KSLocal.Reflection.affineLegs` 验证每一枚相邻箭头对任意线性零次同伦都非零。`KSLocal.Reflection.identities` 将余评价、Gysin、限制、迹接到三类真正的局部复形复合。

## 为什么局部相消可传到总复形

法坐标成对写作 $f=(f_1,f_2)$、$g=(g_1,g_2)$。单个支撑使用移位后的四槽 Koszul 复形，微分为

$$
(x_0,x_1,x_2,x_3)\longmapsto(0,f_2x_0,-f_1x_0,-f_1x_1-f_2x_2).
$$

`KSFullCoordinates` 独立验证 $K[X_0,\ldots,X_7]$ 上 $g=(X_0,X_1), f=(X_2,X_3)$ 满足所需正则性。`KSFullRestriction` 验证同时令前四个变量为零的替换，核恰为四个法坐标生成的理想，另外四个变量原样保留。`KSFullFree` 与 `KSFullQuotient` 处理有限自由系数及矩阵归约。`KSFullOuter` 和 `KSFullChains` 给出三类 Hom 表与双重 Koszul 表之间互逆的转换，逐项核对微分和最高槽，尤其保留了出发点双支撑上对偶化所需的符号。

将局部次数 $-2,\ldots,2$ 改记为 $0,\ldots,4$，令 $p$ 计覆盖重叠级数。每片独立选择环、模、满足 `Sequence` 的法坐标。设 $D^2=0$、$D$ 提高总次数一且保持按 $p$ 的下降过滤，各过滤商上的微分为双重 Koszul 微分。还允许提高 $p$ 多于一的分量。

1. `KSKoszul.Descent.lower` 证明总次数小于四的余循环均为余边界。
2. `KSKoszul.Descent.detect` 证明总次数四的余循环为余边界，当且仅当每个第零层最高槽都落在对应的法理想倍模中。
3. `KSKoszul.Descent.extend` 证明给定第零层最高槽 $a$，存在以 $a$ 开始的总余循环，当且仅当单独施加 $D$ 后第一层的最高槽落在各自的法理想倍模中。证明从第一层依次求出四次修正，最后一步用最低槽的单射性。
4. `KSKoszul.Nerve.localToCech` 从余面恒等式、与局部微分交换、保持局部次数这三项出发，构造带符号 Čech 总微分。上述存在条件此时恰是两个限制之差在交集上为零。
5. `KSLocal.Cover.mixedWitnesses`、`sourceWitnesses`、`targetWitnesses` 只要求反演与箭头等式在交集的系数环上成立。给定两路的局部提升，只需第一路的首重相容性和一个非空交集，就能构造两路的总余循环并证明表示同一非零类。若总余循环已给定，可直接用 `KSFullGlue`。
6. `KSLocal.Reflection.allEight` 在同一八变量仿射片上取任意非空标记集的重复覆盖，逐级删去一个坐标形成限制，取交错和。对任意反演和任意法理想扰动，八组结论不再需要额外的相容假设。

## 复核

本包不依赖其他本地证明包。Lean 版本锁定为 4.37.1，Mathlib 与全部依赖的提交号记录在 `verify.py`。在本目录执行以下命令，将路径指向已编译的依赖目录。

```text
python -X utf8 verify.py --packages /path/to/.lake/packages
```

脚本在空临时目录中依次用 `--trust=0 -j1 -DwarningAsError=true` 编译 45 个本地模块，检查 326 条声明的公理仅来自标准三公理。`PATHS.txt` 是独立的只读证明项观察器，核对 121 条依赖路径。最后检查所有本地文件都在审计入口的导入闭包中，用 `leanchecker --fresh KSFullLocalAudit` 从空环境回放整个导入闭包。审计记录见 `AUDIT.txt`。
