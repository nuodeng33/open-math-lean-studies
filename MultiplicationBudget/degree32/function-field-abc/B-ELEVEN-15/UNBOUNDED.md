# B11 的无界乘子图恰贡献两个简单复解

沿用 [B9 §1](../B-NINE-15/README.md) 中心化后的 $L$ 和
[B7 §2](../B-SEVEN-15/README.md) 的 $R,P,Q,G,F$。
令 $h=o_5,\ u=o_4,\ v=o_3,\ p=o_2,\ q=o_1$，取
$$
 \lambda=v/u,\qquad \mu=p/u,\qquad \nu=q/u,\qquad
 U=L_{14},\quad T=L_{13},\qquad
 C_*=\frac{35\lambda^3-60\lambda\mu+24\nu+12\lambda U-8T}{16}.
$$
此处 $U$ 只记第二权输入。假设 $uvC_*\ne0$，这是一般靶条件，
因为 $\nu$ 的系数非零。固定这些中心化靶值，令 $h\to0$。
论证也允许其余靶坐标趋到同一一般基值。

**结论。** 形状无界且归一后 $\max(|a|,|k|)\to\infty$ 的部分，
在每个充分小非零复 $h$ 上恰有两个简单解。写
$$
 m_0=-\frac{2C_*}{7\lambda},\qquad
 h_0=-\frac{v m_0^3}{2}=\frac{4u C_*^3}{343\lambda^2}.
$$
若靶为实，$h/h_0>0$ 时两解皆实，$h/h_0<0$ 时两解互为非实共轭。
本篇仅计算这个图，不对有界乘子图或整个 B 逆作计数。

## 1　排除 $k$ 占非消失比例的方向

将原形状坐标各乘 $t,t^2,t^3,t^4$，其中 $t\to0$，使其极限
有限且不全为零，下文 $A,d,r,c$ 表示缩放后的坐标。设
$$
 \bar L=1+\sum_{i=2}^{13}t^i L_{16-i}x^i,\qquad
 \bar C=1+Ax+dx^2+rx^3+cx^4,\qquad
 \theta=[x^3]\sqrt{\bar L}\,\bar C^{-3/2}.
$$
$R,P,Q,G,F$ 均在缩放后计算。只考虑
$$
 b=\frac{u t^6}{n}\ne0,\qquad k=\frac{h b}{u t},\qquad a=b-Ak .
$$
使用的五式为
$$
 \begin{aligned}
 R+aA+kd&=b\lambda t,\\
 P+ad+kr&=b\mu t^2,\\
 Q+ar+kc&=b\nu t^3,\\
 2G+\frac{u^2t^{23}}{b^2}+\frac{k(4a+3Ak)}{8}&=0,\\
 4F-2(a-Ak)R-2kP+k^2\theta&=0.                         \tag{1}
 \end{aligned}
$$

若有子列 $|k|\to\infty,\ a/k\to s\in\mathbb C$，则 $b/k$ 有界。
前三式除 $k$，极限依次给出 $d=-sA,\ r=s^2A,\ c=-s^3A$。
于是 $A\ne0$，可重选复尺度使 $A=1$，并以 $s$ 记新极限。
末式除 $k^2$，必要条件为
$$
            0=\theta_{\rm lim}=-\frac{35+60s+24s^2}{16}.
$$
当 $s=-1$ 时右端为 $1/16$，故已排掉 $b/k\to0$。
**至此**才可在第四式除 $k^2$ 后丢掉含 $b$ 的分母项。
该式给出 $4s+3=0$，但此时 $\theta_{\rm lim}=-7/32$，仍然矛盾。

所以在所求无界图必有 $|a|\to\infty,\ k/a\to0$，且 $b/a\to1$。
前三式除 $a$ 得 $A,d,r\to0$，故 $c$ 的极限非零。
可重选复尺度使 $c=1$。上述重选尺度均只乘趋于非零数的因子，
因为可先对根的选择取子列。

## 2　以 $m=1/a,\ w=k/a$ 作局部参数

写 $D=1+Aw$，在极限处它为单位。前三式乘 $m$、第四式乘 $m^2$
得到
$$
 \begin{aligned}
 A+wd+mR&=\lambda tD,\\
 d+wr+mP&=\mu t^2D,\\
 r+w+mQ&=\nu t^3D,\\
 w(4+3Aw)/8+2m^2G+u^2t^{23}m^4/D^2&=0 .                \tag{2}
 \end{aligned}
$$
这四式在原点对 $(A,d,r,w)$ 的导数为
$$
 \begin{pmatrix}
 1&0&0&0\\
 0&1&0&0\\
 0&0&1&1\\
 0&0&0&1/2
 \end{pmatrix}.
$$
因此有唯一的局部解析解，参数为 $(t,m)$。由第四式，$w$ 解析地
被 $m^2$ 整除。最后一式乘 $-m/2$ 后，代入此解析解得到
$$
        H=(1-Aw)R+wP-2mF-\frac{w^2\theta}{2m}=0.             \tag{3}
$$
$H$ 在 $m=0$ 也解析。对任意充分小 $m$，令 $t=0$，则
$A=r=w=0$ 且 $d+mP=0$ 给出 (2) 的解。此时 $\bar L,\bar C$
只含偶次，$R,Q,G,F,\theta$ 均为零。唯一性给出 $H(0,m)=0$，
故 $H/t$ 解析。原图中 $t\ne0$，除 $t$ 不改所求零点。

## 3　解出 $m$ 并确定回返重数

在 $(t,m)$ 的幂级数中给 $t,m$ 权 $1,2$，写 $O_{\ge j}$ 表示
每个单项的权至少为 $j$。对 $\zeta^4=1$，(2) 在
$$
  (t,m,A,d,r,w)\longmapsto
  (\zeta t,\zeta^2m,\zeta A,\zeta^2d,\zeta^3r,\zeta^3w)
$$
下等变。因此唯一解析解 $A,d,r,w$ 的权分别为
$1,2,3,3\bmod4$，特别各自至少为 $1,2,3,3$。
把 $c=1$ 后的各行按权展开得
$$
 \begin{aligned}
 R_3&=(35A^3-60Ad+24r+12AUt^2-8Tt^3)/16,\\
 R&=R_3+O_{\ge7},\qquad 8G=R_3+O_{\ge7},\qquad \theta=-R_3,\\
 P&=3/4+O_{\ge4},\qquad Q=-9A/8+O_{\ge5},\qquad F=A/2+O_{\ge5}.
 \end{aligned}                                                     \tag{4}
$$
这里 $R_3$ 仍按变量 $A,d,r$ 写出。计算时在 $\sqrt{\bar L}$
只用 $1+(Ut^2x^2+Tt^3x^3)/2$，更高权项不参与。
第四式先改善到 $w=O_{\ge7}$，再由前三式得
$$
 \begin{aligned}
 A&=\lambda t+O_{\ge5},\qquad
 d=\mu t^2-3m/4+O_{\ge6},\\
 r&=\nu t^3+9\lambda tm/8+O_{\ge7}.
 \end{aligned}
$$
所以 $R=C_* t^3+(9/2)\lambda tm+O_{\ge7}$，由 (3)
$$
              H/t=C_* t^2+(7/2)\lambda m+O_{\ge6}.            \tag{5}
$$
因 $\lambda\ne0$，再用隐函数定理，唯一得到
$m=m_0t^2+O(t^6)$。在此曲线上
$$
 \begin{aligned}
 R&=\lambda m_0t^3+O(t^7),&
 G&=\lambda m_0t^3/8+O(t^7),\\
 w&=-\lambda m_0^3t^7/2+O(t^{11}),&
 h&=u t w/D=h_0t^8+O(t^{12}).
 \end{aligned}                                                     \tag{6}
$$
特别对非零小 $t$，$m\ne0,\ b=D/m\ne0$，恢复
$n=u t^6m/D\sim u m_0t^8$，且 $\theta/t^3\to-\lambda m_0\ne0$。
这两次隐函数消元均可逆，不需要预设 $m$ 与 $t$ 的相对阶。

由等变性及唯一性，$h$ 是 $\delta=t^4$ 的解析函数，
$h=h_0\delta^2+O(\delta^3)$。所以每个充分小非零 $h$ 恰有两个
邻近的 $\delta$，均简单。原坐标
$$
          (A/t,\ d/t^2,\ r/t^3,\ 1/\delta,\ u t^6 m/D)
$$
在 $t\mapsto\zeta t$ 下不变，两个不同的 $\delta$ 则由原常数项区分。
因而没有额外四倍计数。对每个非零 $t$，加入变量 $h$ 和关系
$h=u t w/D$ 等同于局部换坐标，在固定 $A,t$ 时这一步的逆由
$m=D n/(u t^6)$ 和 $w=h/(u t-Ah)$ 给出。原形状常数项
$1/t^4$ 对 $t$ 的导数不为零。结合 (2)、(5) 两个非零主元及
$dh/dt\ne0$，原五式在固定 $h$ 下也都是简单点。

实靶上所有级数满足实结构。若 $\delta$ 为实，其四次根的共轭
只差四次单位根，因而上述原坐标全实。反向由 $1/\delta$ 立即成立。
由 $h/h_0=\delta^2(1+O(\delta))$ 的实解析单位可取正平方根，
得到开头的实支数。全部隐函数步骤均容许其余靶量作参数。
反过来任一无界乘子解列都可按 §1 取子列归到此图，必进入两次
隐函数定理的唯一性邻域，故没有其他无界乘子方向。

在本目录运行 `python -IB unbounded.py`，以 SymPy 精确核对
两个排除值、(4) 的最低权项、(2) 的行列式、(5) 的主元和
(6) 的首项。无界图分类和回返计数为上述经典证明。
