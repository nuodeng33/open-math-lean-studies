# L23：$p=5/3$ 下界的任意宽度严格极值至多两条标量射线

**结论。** 固定两个有限输出维数，允许任意有限列数和相容块宽度，实、复均可。若 $p=5/3$ 存在严格下界违例，则该环境中 $\|C_p(T)\|_p/\|T\|_p$ 的任一全局最大点均至多有两条相异的非零标量列射线。因此按 [L01 §2](L01-positive-signed-span.md) 保持最坏值可消到两列。**一般两列并未由本篇排除**。经典推导加整数与仿射区间证书，未 Lean。

## 1. 下侧的输入条件

反设含三条相异射线；其标量列外积张成实二阶对称阵空间。取 $q=5,\ H=(C_p(T)C_p(T)^\top)^{1/6},\ W=(TT^*/\gamma)^{1/6}$ 如 [L21a](L21a-all-lower-half-powers.md)，同除以 $H$ 原最大谱值。设 $H$ 谱为 $1,r$，$b=\sqrt r$，短行在谱点 1 的权为 $w$，$c=w/[(1-w)b^5]$。由 [L05](L05-three-ray-lower-bound.md)、[L17a §1](L17a-dual-moment-large-spectrum.md) 的带符号、含奇异支撑结论，行质量配平，短行压缩严格，$\Delta_1>0$。又 L21a 给出 $\Delta_{5/2}\ge0$。这些足以使用 [R17 (1)](R17-fifth-mixed-moments.md)；其中 $v$ 即本稿 $b$，$\Delta_i$ 始终是实际 $W$ 相对 $H$ 的 $\mathcal W_i$ 差。

[L19](L19-two-channel-support.md) 的 $\mathcal D_5=2\mathcal W_1+2\mathcal W_2$ 与 L05 的三射线方向给 $\Delta_2+\Delta_1\le0$。$c\ge1$ 已由 [L20 总引](L20-index-balanced-three-rays.md) 排除。其余 $c<1$ 用 R17 的混合矩引理：$\tau\le0$ 接 R15，$0<\tau\le1$ 用 $\Delta_2+\tau\Delta_1>0$，只余
$$
 0<b<2/5,\qquad G>0,\quad P>0,\qquad w< b^7G/(P+b^7G),       \tag{1}
$$
$G,P=P_1$ 如 R17 (3)。$G/P\le5/3$，因为 $G\le5,\ P\ge3$。以下处理该域；**不用 R17a 的上侧伸缩假设**。

## 2. 长行的一次变分与两点双切

用长行投影 $P_L$，参考谱分布 $\nu_*=(1-w)\delta_1+w\delta_r$，记 $D_i=1-w+wr^i$。同 [L22](L22-sixth-lower-long-poles.md) §1 的下侧行伸缩与互补压缩，改指数 $6/7$ 为 $5/6$。具体令
$$
 T=r^6,\qquad T+w(1-T)<L=\ell^6<1,\qquad y=rz,\quad Y=y^6,
$$
$$
 z^6=\frac{L-T-w(1-T)}{L(1-w(1-T))-T},\qquad
 w=\frac{(1-z^6)(L-T)}{(1-T)(1-Lz^6)},\qquad 0<z<1 .
$$
置 $Q_\ell(x)=\sum_{i=0}^5 \ell^{5-i}x^i,\ P_j(x)=\sum_{i=0}^3 j^{3-i}x^i$。可用的凸势 $\mathcal F$ 五次齐次，在 $\nu_*$ 的变分为
$$
 \begin{aligned}
 F(x)&=x^5/Q_\ell(x)+\eta x^5/Q_y(x),\qquad
 \eta=\ell(1-Y)(T-Y)/[y(1-L)(L-T)],\\
 M&=w+(1-w)r^4,\quad j=M^{1/4},\quad B=r^4/M,\quad K=(1-B)(1-M),\\
 Z(x)&=Bx+K x^4/P_j(x),\qquad f(x)=F(x)+\mu Z(x),\quad\mu\ge0 .
 \end{aligned}
$$
确实用 $k_\nu(u)=\int x^6/(u+x^6)d\nu(x)$，$1+\xi=LY/T$，伸缩势的积分核为 $u^{-1/6}[\xi k-\log(1+\xi k)]$。单极 $j_0^6$ 的变分给公共正系数乘 $x^5/[j_0 Q_{j_0}(x)]$，故主副留数比还需乘 $\ell/y$。互补势如 L17a (4)，去掉正常数 $5/4$。两类都在长行同一谱基上满足对角 Jensen 与参考上限，对奇异谱以连续值计算。

令 $X=\sqrt x,\ F_*(X)=f(X^2),\ h(X)=D_3 X^4+D_2 X^6$。按 [R17a (2)](R17a-fifth-long-pole.md) 的**纯代数**引理，取
$$
 \begin{aligned}
 H_0&=2(1-b)^3(1+b)(2b^2+b+2)(D_3-bD_2),\\
 \lambda&=\frac{(1-b^5)(bF_*'(1)+F_*'(b)/b^3)-10 b(F_*(1)-F_*(b))}{H_0},\\
 A&=(\lambda h'(1)-F_*'(1))/5,\qquad
 \beta=[F_*(1)-F_*(b)+A(1-b^5)-\lambda(h(1)-h(b))]/(1-b^5)^2,\\
 \alpha&=A-2\beta,\qquad E=\lambda h(b)-F_*(b)-\alpha b^5-\beta b^{10}.
 \end{aligned}
$$
则 $\Pi(X)=F_*(X)+E+\alpha X^5+\beta X^{10}-\lambda h(X)$ 在 $b,1$ 有双零。下证
$$
                 E,\lambda,\alpha,\beta>0,\qquad \Pi(X)\ge0\quad(X\ge0).          \tag{2}
$$
由此设 $m_i=\int x^i d\nu(x)$，$\mathcal E=\mathcal F+\alpha m_{5/2}^2/(2D_{5/2})+\beta m_5-\lambda m_2m_3$。尺度求导给 $5\mathcal E_*=\tfrac12\int\sqrt x\,\Pi'(\sqrt x)d\nu_*=0$；固定 $m_2=D_2$ 后对分布取凸支撑，$\mathcal E\ge\int\Pi(\sqrt x)d\nu\ge0$。五次齐次性恢复一般有限谱分布，包括全零。选 $P_L W^2P_L$ 的正交单位谱基，按 L22 §2 的同一求和（$m_2m_3$ 精确，$m_{5/2}^2$ 取对角平方和上限），得
$0\le\lambda\Delta_2-\alpha\Delta_{5/2}/(2D_{5/2})$；换行不变。故 $\Delta_2\ge0$，矛盾。

## 3. 纯伸缩图

以 $\ell=r^{3/5}$、$z=z_0=13/20$ 代入 §2 的 $w$ 式记得 $w_*$。当 $w\le w_*$，固定上述 $\ell$，取 $z\in[z_0,1)$（关于 $z$ 严减），$\mu=0$。用 [check_l23a.py](check_l23a.py)，$t=b^{1/5}\in(0,5/6)$，$O=(1-T)(1-Lz^6)$，以 $O h$ 替 $h$ 并把 $\lambda$ 除以 $O$。同 R17a §4，令 $Q=Q_\ell(X^2)Q_y(X^2),\ m=y(1-L)(L-T),\ \mathrm{Den}=m Q(1)^2 Q(b)^2$。清分母 $10(1-b^5)O H_0\mathrm{Den}$，长除 $\Pi Q$ 的两个双因子，余项为零。验证 $\lambda$ 的分子及 $E,\alpha,\beta$ 对应整式、商的第 0–26 次系数，先剥去公共 $t$ 幂，置
$t=5U/[6(1+U)],\ z=(13+20V)/[20(1+V)]$，按各自双次数清正分母，31 张表所有系数严格正。$V=0$ 仍成立。

## 4. 混合图及尾端

当 $w\ge w_*$ 且满足 (1)，取 $L=3M/2$，于是 $T+w(1-T)<L<1$，因为 $r^6<r^4$ 且 $M\le(5/3+b)r^{7/2}$。置
$$
 v=j^{1/6},\quad u=r/j,\quad a=\sqrt u,\quad b=v^3a,\quad
 e=a^3/v,\quad\mu=j/u^2,\quad \ell=(3/2)^{1/6}v^4 .
$$
$M\ge T+w_*(1-T)\ge(1-z_0^6)r^{18/5}$，故
$e=r^{3/2}M^{-5/12}\le(1-z_0^6)^{-5/12}<1.04$。
另由上界 $j\le(5/3+2/5)^2u^7<4.5u^7,\ \mu\le4.5u^5$。在 $(v,a,e)\in[0,1]^2\times[0,1.04]$ 上，[check_l23b.cpp](check_l23b.cpp) 仅按这些必要条件、$ve=a^3$ 和 (1)（末项等价 $v^3(1-B)P<a^7 G(1-M)$）剪枝。可取直接求值或上述包络。

令 $\chi=r/\ell,\ a_0=r^3/\ell^5=e^2/(3/2)^{5/6}$。在 $x=rY'$ 有
$$
 \frac{f(rY')}{r^2}=\frac{a_0 Y'^5}{\sum_{i=0}^5(\chi Y')^i}
  +\frac{(\eta/r^2)Y'^5}{Q_z(Y')}+uY'
  +\frac{K Y'^4}{\sum_{i=0}^3(uY')^i},\qquad
 \frac\eta{r^2}=\frac{a_0(1-z^6)(1-Tz^6)}{z(1-L)(1-T/L)} .
$$
其中 $\mu B=ru,\ \mu r^2/j^3=1$。在 $Y'=1$ 取值及导数，得到 $f(r)/r^2,f'(r)/r$；代码中的 E 是 $E/r^2$。记
$$
 \mathscr R(X)=\Pi(X)Q_\ell(X^2)Q_y(X^2)P_j(X^2)
  =(X-b)^2(X-1)^2\sum_{i=0}^{32} U_i X^i.
$$
验证所有 $U_i>0$：

* 低次 $0\le i\le17$（下述小尾只需至 15），在 $X=bZ'$ 用上式 $Y'=Z'^2$ 清分母，得到 $\mathscr R(bZ')/(r^2\ell^5r^5j^3)$。奇次仅 $\alpha b Z'^5$ 乘归一分母。乘 $(1-Z')^{-2}(1-bZ')^{-2}$ 后的前缀系数即为正倍数的 $U_i$。
* 高次 $27\le i\le32$，$\mathscr R$ 从第 36 次起的倒序六项恰为 $\beta,0,\beta h_1,0,\beta h_2-\lambda D_2,\alpha$，$h_i$ 为 $\ell,y,j$ 的 $i$ 次完全齐次对称式。反向除四个一次因子，另核 $U_{27}> b U_{28}$。
* 中段，记 $B_l=[X^l](\mathscr R(X)/(1-X)^2)$。用
$U_i=B_{i+2}+2b U_{i+1}-b^2U_{i+2}$ 从 $i=26$ 递降至 18。在 $v>1/2$ 的盒直接核算，或仅验 $B_{20},\ldots,B_{28}>0$：递推展开后 $B_l$ 权为 $(l-i-1)b^{l-i-2}$，另有 $b^{27-i}[(28-i)U_{27}-(27-i)bU_{28}]>0$。

**小尾**：若盒上 $v<.0049$，程序另验 $\lambda<7,K>.9$，此处证明 $B_{18},\ldots,B_{28}>0$，故中段递推可至 $i=16$。因为 $y\le j\le\ell$，三分母乘积的 $x^k$ 系数至多 $24\ell^{13-k}$。对 $20\le l\le28$，记 $d_l=\lfloor l/2\rfloor$。$x^5 Q_y(x)P_j(x)$ 的一项、与 $-\lambda h$ 的全部负项分别给
$$
 B_l\ge j^{\max(13-d_l,0)}
       -48\lambda(1+\ell)(1-\ell)^{-2}\ell^{15-d_l}>0 .
$$
确实用到的正项取 $Q_y$ 首一项，$P_j$ 取 $\min(d_l-10,3)$ 次，负项的前缀权至多 $2(i+1)$（从允许最高次往下数 $i$ 次）。正项与 $\ell^{15-d_l}$ 的比至少 $(3/2)^{-5/6}v^{-2}$。
对 $l=18,19$，分母乘积的 $x^k$ 系数在 $k\le7$ 还至多 $24\ell^5 j^{8-k}$，由 $\mu K x^4 Q_\ell Q_y$ 的 $x^9$ 项得
$$
 B_l\ge \mu K\ell^5-48\lambda(1+j)(1-j)^{-2}\ell^5 j>0 ,
$$
因 $\mu K/j=K/u^2\ge.9/(1.04v)^{4/3}>900$。以上闭盒只外包正参数，不在 $r=0$ 取实际双节点。

## 5. 复算

Python 3 + SymPy 精确整数，C++17 采用 [R12 §4](R12-long-row-compact.md) 的 IEEE binary64 最近舍入仿射外包、零异常断言，同一目录须有 [check_r12.cpp](check_r12.cpp)；不启用 fast-math、乘加融合或 NDEBUG。

~~~text
python3 -IB check_l23a.py
g++ -std=c++17 -O3 -frounding-math -ffp-contract=off check_l23b.cpp -o /tmp/check_l23b
/tmp/check_l23b
~~~
图 A 首末 Y 201 285 26 7722、Q26 206 386 33 13158，图 B 输出 OK: 111834 223667 33（含剪枝叶、节点、最大深度）。
