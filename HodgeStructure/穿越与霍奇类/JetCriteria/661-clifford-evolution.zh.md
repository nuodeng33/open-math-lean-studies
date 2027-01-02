# 用一个短的解析初值问题同时开出全部陈形式

取 [660](./660-clifford-words.zh.md) 的 $S,\nabla,c,F_*,R$。给定任何实解析的实奇次形式
$$
                \beta=(\beta_1,\beta_3,\ldots,\beta_{2n-1}).
$$
则同一固定 Hermite 丛 $S$ 有一实解析酉联络 $D$，满足每个 $1\le a\le n$ 的形式恒等式
$$
                   \operatorname{ch}_a(D)
                   =\operatorname{ch}_a(\nabla)+d\beta_{2a-1}.          \tag{1}
$$
无小量条件。全部校正使用同一丛中互相作用的矩阵。

## 一　把大参数从方程移到最后的取值点

用实参数 $\epsilon$，令未知量 $B$ 为 $\mathfrak u(S)$ 值一形式，随实时间 $v$ 变动。定义
$$
 \begin{aligned}
  \mathcal F(\epsilon,B)
      &=(c+B)\wedge(c+B)+\epsilon d_\nabla B+\epsilon^2 F_\nabla,\\
  b(\epsilon)&=(\epsilon^{2a-2}\beta_{2a-1})_{1\le a\le n}.
 \end{aligned}
$$
其中微分只对 $X$ 变量取。求解
$$
        \partial_v B=R\big(\mathcal F(\epsilon,B)\big)b(\epsilon),
                            \qquad B|_{v=0}=0.                         \tag{2}
$$
在 $\epsilon=0,\ B=0,\ \partial_X B=0$ 时，曲率参数恰为 $F_*$。所以 (2) 在这个初始值附近为实解析的一阶正规系统，时间导数已在一边，另一边只用空间一次导数。即便逆矩阵关于这些导数非线性也无妨。

用 [Cauchy–Kovalevskaya 定理，Gantumur 定理 18](https://www.math.mcgill.ca/gantumur/math580f11/downloads/notes2.pdf#page=9)，把 $\epsilon$ 也列为一枚空间变量，方程中并不对它求导。在实解析局部坐标、丛标架中应用该定理，或复化系数后用唯一性取回实解。对每个 $x_0$ 得到一枚邻域和正的 $\epsilon,v$ 共同半径。方程本身与标架无关。交叠处两解在初始面附近由唯一性相同，沿时间作解析延拓即在公共范围相同。由 $X$ 紧，有限覆盖并统一缩小半径，可在整个 $X$ 上得到 (2) 的解，且各处保持在 (660.1) 满射的开部。没有要求解析解延拓到任意长度。

## 二　终点的原函数甚至逐点等于所给输入

固定任一充分小的 $\epsilon>0$，只走 $0\le v\le\epsilon$。令
$$
           D_v=\nabla+\epsilon^{-1}(c+B(\epsilon,v)),\qquad
           F_{D_v}=\epsilon^{-2}\mathcal F(\epsilon,B).
$$
直接代回 [660 式 (1)](./660-clifford-words.zh.md)，得
$$
 \begin{aligned}
   \mathcal L_{F_{D_v},a}(\partial_v D_v)
      &=\epsilon^{-(2a-1)}
              \mathcal L_{\mathcal F,a}(\partial_v B)\\
      &=\epsilon^{-(2a-1)}\epsilon^{2a-2}\beta_{2a-1}
       =\epsilon^{-1}\beta_{2a-1}.
 \end{aligned}
$$
故这段路径的各次 Chern–Simons 积分形式就是 $\beta$ 本身，未模恰当形式。前一段从 $\nabla$ 到 $D_0=\nabla+\epsilon^{-1}c$ 用直线走，[660 式 (2)](./660-clifford-words.zh.md) 表明这段的各次积分形式为零。对两段取外微分，$D=D_\epsilon$ 满足 (1)。

这是实解析结果，不从光滑 Cauchy 问题推出存在。若 $\beta$ 仅光滑，实解析逼近所得的联络不由本证保证有任何一致界。
