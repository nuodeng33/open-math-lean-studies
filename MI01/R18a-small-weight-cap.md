# R18a：连续指数三射线余支的显式小权入口

**范围。** 取 [R18](R18-continuous-mixed-moments.md) 的谱变量：$4\le q\le6$，$K=q-1$，$H$ 的谱归一为 $1,r$，$0<r<1$，短行在 $1$ 处的标量谱权 $0<w\le1/2$。设
$$
 s=6/q,\qquad t=r^{1/s},\qquad h=t^{3-s},\qquad c=\frac{w}{(1-w)t^3}.
$$
若 $c\le1,\ \tau>R$（R18 的 $\tau$、[L19](L19-two-channel-support.md) 中 $a=q/3$ 时的 $R=\alpha/\beta$），则
$$
 0<t<1/2,\qquad 
 w<\delta_n\left(\frac65 r^{H_n}-r^K\right),\qquad
 a_n=(1/2-1/n)q,\qquad H_n=\frac{K(K-a_n)}{K-1},                     \tag{1}
$$
其中

| $q$ | $s$ | $n$ | $\delta_n$ |
|---|---|---|---|
| $[16/3,6]$ | $[1,9/8]$ | 6 | $3/4$ |
| $[4,16/3]$ | $[9/8,3/2]$ | 8 | $1/2$ |

在 $q=16/3$ 两条同时成立。每行的 $a_n$ 亦可代入 L19：$u=q-2a_n=2q/n$ 介于 $\max(1,q-4)$ 与 $\sqrt{(q^2-4)/5}$ 之间。因此若再有 R18 的三射线极值前提，必有 **$\Delta_{a_n}<0$**。这是对上下两侧的共同入口：上侧 $p=2q/(q-1)$ 按 R18 §1，下侧 $p=2q/(q+1)$ 所需半幂由 [L21a](L21a-all-lower-half-powers.md) 保证，$c\ge1$ 另由 L20 的平衡权结论排除。单独的 (1) 不是排除三射线，更不是两射线结论。经典推导与仿射算术证书，未 Lean。

## 1. 接触系数与消元

有 $R>2/5$。用 L19 §1 的 $v=-\log r/2$ 和 $F,G_1^*=G_{q-2},G_2^*=G_{q/3}$，把接触系数看作 $v$ 的函数。对接触的值和斜率求导得到
$$
 \alpha'G_1^*+\beta'G_2^*=0,\qquad
 \alpha'(G_1^*)'+\beta'(G_2^*)'=F''-\alpha(G_1^*)''-\beta(G_2^*)''>0.
$$
严格号由 L19 §2 的精确二重零及非负性；当前 $u=q/3$ 不遇到两种恒等式。由 L19 (2) 得 $\alpha'>0,\ \beta'<0$。$F$ 在零的二、四次项系数是 $q(q-1)(q+1)/3,\ q(q-1)(q+1)(3q^2-2)/90$。与两 $G$ 的对应项配平（或取两 Wronskian 的首非零项比），得
$$
 \lim_{v\downarrow0}R=\frac{2q^2(q+3)}{81(q-1)(q-2)}
   =\frac25+\frac{2(q-6)(5q^2-36q+27)}{405(q-1)(q-2)}\ge\frac25.
$$

由 R18 §§2–4，$0<t<3/4,\ 0<c<c_*=(\Gamma-t)/(1-\Gamma t)<\gamma_0=(q-3)/(q-2)$，
$$
 X=(1-t)\mathcal A/\mathcal D\in(0,3/2],\qquad
 \tau=\frac{t^{2-s}X(1-c/c_*)}{c+h}.
$$
$\mathcal A,\mathcal D$ 取 R18 (7)。故 $X>Rt$，且
$$
 w<\frac{w}{1-w}=ct^3<
 t^{5-s}\frac{X-Rt}{R+Xt^{2-s}/\gamma_0}.
$$
令 $E=5-s-sH_n$，则 $s(K-H_n)=1+E$，且
$$
 E=
 \begin{cases}
 (s^2-6s+6)/(2(3-s)),&n=6,\\
 (4s^2-25s+30)/(8(3-s)),&n=8.
 \end{cases}
$$
各段严格递减，最小值分别 $11/80,1/8$。故只需在 $X>2t/5$ 的域先排 $t\ge1/2$，再证
$$
 t^E(X-Rt)<\delta_n(6/5-t^{1+E})(R+Xt^{2-s}/\gamma_0).                \tag{2}
$$
若 $t\le2^{-24}$，左端 $\le3/16$，右端 $>(1/2)(6/5-2^{-24})(2/5)$，足够。

## 2. 连续外包证书

[check_r18a.cpp](check_r18a.cpp) 直接复用 [check_r12.cpp](check_r12.cpp) 的仿射核，算术契约同 [R12 §4](R12-long-row-compact.md) 及其 [勘误](R12-erratum.md)；本篇不需三角函数。启用断言、IEEE binary64 舍入到最近，禁止 fast-math 与 FMA 合并。在该目录运行：

```
g++ -std=c++17 -O3 -frounding-math -ffp-contract=off check_r18a.cpp -o /tmp/check_r18a
/tmp/check_r18a
```

用闭单位方形 $(p,z)$，第二变量仿射参数化表中 $s$。负编号 $-n$ 取 $t=1/2+p/4$，检验 $5X<2t$；正编号 $n$ 取 $t=\exp(-(1+23p)\log 2)$，检验 $5X<2t$ 或 (2)。$R$ 不作插值，令
$$
 L=K(1+r^q)-2r(1-r^K)/(1-r),\qquad U=(1-r)(1-r^K),\qquad G=(1-t^2)(1-t^4).
$$
则由 L19 的值、斜率唯一解 $R=(LG'-L'G)/(L'U-LU')$，撇指对 $r$ 求导，分子分母由 L19 (2) 均正。程序在每个需要此商的叶盒直接验证分母正下界。出现任何不可逆或函数级数范围不足即二分；最大深度守卫未触发。完整重放按 $-6,-8,6,8$ 分别为 $62,48,438,354$ 叶，最大深度 $8,6,15,13$，无异常浮点标志。
