# 466　光滑图的体积增量由一张有限整表逐阶恢复

沿 [462](./462-graph-cost-smith.zh.md) 的实流形设定。定义图相对于水平截面的体积增量
$$
         V_M(g)=\operatorname{vol}_{M g_X+g_Y}(\Gamma_g)
                                     -M^{n/2}\operatorname{vol}(X)
$$
其中 $g_X,g_Y$ 为固定黎曼度量。这里减去的是水平截面，尚未减去整份 Kähler 校准。则
$$
             \inf_{g\simeq f}V_M(g)
                 \ \asymp\ \sum_{i=2}^n M^{(n-i)/2}u_i(f) ,
                                \qquad M>0 .                               \tag{1}
$$
只在光滑映射上取下确界。常数与 $f,M$ 无关。左端为零无需有极小元。

## 一　逐点的上下界给出全部尺度

令 $A=dg/\sqrt M$，写 $s_i=\|\bigwedge^i A\|_{\rm HS}$。图在单位源体积元的增量除以 $M^{n/2}$ 后为
$$
                         W=\sqrt{1+\sum_{i=1}^n s_i^2}-1 .
$$
总有
$$
          c_n\sum_{i=2}^n s_i\le W\le \tfrac12 s_1^2+\sum_{i=2}^n s_i .
$$
右边由平方根的三角界。左边在 $\sum s_i^2\ge1$ 时由有限维范数比较，在小于一时由 $W\ge c\sum s_i^2$ 和 $s_i\le C s_1^2$（$i\ge2$）得到。积分后，下界用 [465](./465-graph-cost-lower.zh.md)，上界用 [464](./464-graph-cost-upper.zh.md) 再令任意小项趋零。得 (1)。

若 $u_2(f)>0$，可取**同一张光滑代表**在全部 $M\ge1$ 达到该量级。因为 $u_2(f)\ge1$，464 若取 $\epsilon=1$，额外项合计至多是 $M^{(n-2)/2}$ 的固定倍。在 $u_2=0$ 的一般情形不要求这个同时性。

## 二　何时能连最高次的前置常数也精确留下

若两边都是闭定向连通 $n$ 维、$n\ge3$，则 [464](./464-graph-cost-upper.zh.md) 中还可同时要求
$$
                J_n(g)\le|\deg f|\operatorname{vol}(Y)+\epsilon .           \tag{2}
$$
理由是 462 中顶度自由项生成元可取全部同向单形之和，读出系数的泛函可取固定一枚顶维单形的坐标。由基本类的原始性，这是一份整直和分解。这时靶顶度还可能有以该次为顶的二项块，但下次同调 $H_{n-1}(Y;\mathbb Z)=H^1(Y;\mathbb Z)=0$，这些块全可缩，在 462 已经消去。源亦然，因为 $H^1(X;\mathbb Z)$ 无挠。可特别选择 462 顶维作用为只在一枚源单形上将每枚靶单形按 $|\deg f|$ 次以相应同向覆盖，其余源单形全零。

在 463 第二节，按该次数安排每一靶单形的内盘。参数化顶维面积恰是靶单形体积乘覆盖数，一切低骨架部分为零。464 的内缩在顶维积分中不改变这项，虽然在低阶界里固定换标会改变常数。最后光滑化只损失任意小量，即 (2)。反向下界是通常次数公式。

## 三　测量范围

最高次单项与已知的面积最小化问题有关，参见 [White 对单连通靶的说明](https://projecteuclid.org/journals/journal-of-differential-geometry/volume-20/issue-2/Mappings-that-minimize-area-in-their-homotopy-classes/10.4310/jdg/1214439286.pdf#page=1)。这里控制的是各阶外幂微分的 $L^1$ 读数及二次能量，连同有限系数的消失层。它没有给出 Lipschitz 常数的同阶控制，也没有证明用于逐点伸缩的各种不变量都由同调表决定。没有以此页主张文献首创性。
