# 四维时能否由四式恢复轴空间

[任意维恢复公式](../KSSpectral/KSFullObservable.lean) 要求承载维数 $r>4$。这里在 $r=4$ 给出反例和误差的精确值。所有投影用迹配对定义。最后两个例子直接调用 [KSFinal 的投影](../KSFinal/Power/KSFinalProjector.lean) 及 [四式](../KSFinal/Power/KSFinalOmega.lean)。

设

$$
J=\begin{pmatrix}0&1\\-1&0\end{pmatrix},\quad
C=\mathrm{diag}(J,J),\quad X=\mathrm{diag}(I_2,-I_2),\quad
Y=\begin{pmatrix}0&I_2\\I_2&0\end{pmatrix},\quad
Z=\begin{pmatrix}0&J\\-J&0\end{pmatrix}.
$$

## 一个不改变周期的连续族

取任意 $u^2+v^2=1$，令

$$
B_{u,v}=\begin{pmatrix}u&v\\v&-u\end{pmatrix},
\qquad T_{u,v}=\begin{pmatrix}0&B_{u,v}\\-B_{u,v}&0\end{pmatrix}.
$$

四轴 $X,Y,Z,T_{u,v}$ 的符号为 $(+,+,+,-)$，法向 $X$ 固定。周期复结构 $J_0=YZ$ 固定，极化候选 $XC$ 也固定，且 $J_0XC=I_4$。双线性形式 $C$ 及其逆、上述全部标记和两套四式

$$
\frac12\sum_i\nu_i^{-1}(E_i C)^{\wedge2},
\qquad
\frac12\sum_i\nu_i^{-1}(C E_i)^{\wedge2}
$$

对参数全都相同。见 [四轴计算](./KSFullFixed.lean)、[两种四式](./KSFullCommon.lean)、[周期权核验](./KSFullSharp.lean)。将这一整份观测记为 $D$。估计器可读 $D$ 与待投影的任意 $4\times4$ 矩阵 $M$，但不读隐藏的轴坐标。

真实答案为

$$
\Pi_{u,v}M=\frac14\sum_i\nu_i^{-1}\operatorname{tr}(E_i M) E_i .
$$

[完整矩阵输入](./KSFullHalf.lean) 和 [只测与 $J_0$ 交换的输入](./KSFullSharp.lean) 两种情形，都在任意线序域上得到同一结论。对 $e\ge0$，

$$
\left[\exists f,\ \forall (u,v),M,\quad
  \|\Pi_{u,v}M-f(D,M)\|_F^2\le e^2\|M\|_F^2\right]
 \iff e\ge\frac12 .
$$

这里 $(u,v)$ 遍历单位圆，$\|\cdot\|_F^2$ 是所有矩阵元的平方和。无需假设 $f$ 线性、连续或等变。

* 在 $M=T_{1,0}$ 上，两个允许的真值分别为 $M,0$。该输入本身与 $J_0$ 交换。平行四边形恒等式还推出，临界误差上唯一允许的输出是 $M/2$。
* 设 $\alpha=-\operatorname{tr}(T_{1,0}M)/4$、$\beta=-\operatorname{tr}(T_{0,1}M)/4$。把三根共同轴的投影加上 $T_{\alpha,\beta}/2$，对整个圆的误差平方恰为 $\alpha^2+\beta^2\le\|M\|_F^2/4$。见 [误差恒等式](./KSFullRisk.lean)。

这是这一个观测协议的阈值。它不排除额外几何输入或别的对应生成轴投影，也没有给出霍奇猜想反例。

## 改变周期时的另一种退化

取 $B_t=\begin{pmatrix}1&t\\0&1\end{pmatrix}$，将 $X,Y,Z$ 同时按 $\mathrm{diag}(B_t,I_2)$ 共轭，得到 $X,Y_t,Z_t$。两根或三根轴的四式分别对 $t$ 恒定。

* [两轴](./KSFullAmbiguity.lean) 的同一输入 $Y$ 的像为 $Y_t$，其从零开始的 $(0,3)$ 坐标为 $t$。任意特征零域上该坐标可取整个域的值，且各轴空间两两不同。
* [三轴](./KSFullBoundary.lean) 的同一读数为 $t/2$。$J_t=Y_tZ_t$ 的平方为 $-I$，极化 $XC$ 固定且 $J_tXC$ 正定，参见 [显式平方和](./KSFullPolarized.lean)。若观测不含 $J_t$ 本身，只含形式、度量符号和两种四式，任何规则都没有统一有限绝对误差界。

后一个实验允许周期变化且不向估计器提供周期。它和前一节固定周期的相对误差问题有不同的输入与代价。

## 核验

在本目录以 Lean 4.37.1 运行

```text
python -B verify.py --packages /path/to/.lake/packages
```

默认取同级目录 `../KSSpectral`、`../KSFinal` 及 `../KSFinal/Power`，可由 `--spectral`、`--final`、`--power` 指定。脚本从空临时目录用 `--trust=0 -j1 -DwarningAsError=true` 重编 42 个本地模块，核对 166 条声明只用标准三公理的子集及 43 条证明依赖路径，检查所有本地模块确在入口的导入闭包内，最后用 `leanchecker --fresh KSFullCriticalAudit` 完整回放。
