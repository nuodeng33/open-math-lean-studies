# 不给平坦芽也不指定霍奇提升，只测一个高次矩阵

$X$ 为任意固定光滑连通复射影簇，$\dim X=M=2n\ge4$，极化很丰沛。令 $F\in S_d=H^0(X,\mathcal O_X(d))$ 给出光滑 $Y$，$0\ne\lambda\in H^{2n}(X,\mathbb Q)$ 是本原霍奇类。取任一复相对提升
$$
      e\in H^{2n}(X,Y;\mathbb C),\qquad e\mapsto\lambda .
$$
既不要求 $e$ 本身位于 $F^n$，也不要求存在平坦芽。这种提升总存在，因 $\lambda|_Y=0$。仍记 $K_j=H^0(X,K_X(j))$。只取一次矩阵
$$
      B_e:S_d\times K_{2nd}\longrightarrow\mathbb C,\qquad
                  (P,\eta)\longmapsto \int_e\frac{P\eta}{F^{2n+1}} .
$$

**手证结论。** 固定 $0\le l\le n-1$。若 $d$ 足够大，且某个光滑 $Y$ 和某份复提升满足
$$
              \operatorname{rank} B_e\le c_l d^{n+l+1} ,             \tag{1}
$$
其中正常数 $c_l$ 只需依赖固定环境和 $l$，则 $\lambda$ 支撑于一组 $n-l$ 份 $\lfloor\eta d\rfloor$ 次方程的公共零点，维数至多 $n+l$。$\eta>0$ 可预先指定得足够小，相应改变 $c_l$。$l=1$ 时这给出原类代数性。$l=n-1$ 时秩的尺度是整个方向空间同阶，只要占比足够小便得原类支撑在一个除子上。$n=2$ 时这两种情形一致。尚未证明一般输入都能满足这个界。

## 1　由一次测量选出低次方程

对 $a\ge0$ 写 $E_a$ 为周期 $\omega\mapsto\int_e\omega/F^{n+a+1}$ 的齐次消去理想。因直接约分，
$$
          E_a\subset E_{a-1}\quad(a\ge1),\qquad
               \dim S_d/(E_n)_d=\operatorname{rank}B_e .
$$
固定足够大 $m_0$，使 $K_{m_0}S_j=K_{m_0+j}$ 对 $j\ge0$ 成立。取 $K_{m_0}$ 一组基，将 $E_n$ 在次数 $\le D=(2n+1)d-m_0$ 截取为至多 $u=\dim K_{m_0}$ 个 Artin Gorenstein 理想之交，socle 次数均为 $D$，零泛函略去。每个分量在次数 $d$ 的 Hilbert 值不超过 (1)。

取 $\gamma=\lfloor\eta d\rfloor$。由 Gorenstein 对偶和普通单项式删一位计数，得
$$
       h_{E_n}(\gamma)
        \le u\frac{\binom{D-\gamma+A}{A}}{\binom{d+A}{A}}
                 c_l d^{n+l+1},
$$
其中 $A+1=h^0(X,\mathcal O_X(1))$。确实 $D-\gamma\ge d$，在 $d$ 以上截面环与齐次坐标环相同。对每个商的初始单项式理想，标准单项式按指数带权去掉一个变量，累计得到 $(j+1)h(j+1)\le(j+A+1)h(j)$。迭代即上式。对小 $c_l$，右边严格小于 $\binom{\gamma+n+l+1}{n+l+1}$。因此 $(E_n)_\gamma$ 的基点维数至多 $n+l$，否则高维分量上存在 $n+l+2$ 个代数独立的一次式。一般选出 $n-l$ 份 $Q_i\in(E_n)_\gamma$，公共零点 $W$ 维数至多 $n+l$。置 $J=(Q_i)$。

## 2　无穷阶由梯度强制

对 $0\le a\le n$ 已有 $J\subset E_a$，故 $J^{a+1}\subset E_a$。令 $a\ge n+1$，假设 $J^a\subset E_{a-1}$，取一份 $J^{a+1}$ 的生成元乘积 $P$。$P$ 及其所有齐次导数均在 $E_{a-1}$。由相对降极点式得
$$
                      P\mathcal J_F\subset E_a .
$$
这一步只需固定 $e$ 对补集内的全微分积分为零，不使用任何移动切空间。梯度理想在次数 $d+s_0$ 无基点，故由 $2n+1$ 份一般式子和无基点 Koszul 复形，所有次数 $\ge (2n+1)(d+s_0)+C_0$ 的式子均在 $\mathcal J_F$。选 $\eta<1/(2(n+2))$，则对于所有 $a\ge n+1$ 同时有
$$
             (n+a+1)d-m_0-(a+1)\gamma
                          >(2n+1)(d+s_0)+C_0 .
$$
若 $P\notin E_a$，取一份不被消去的顶次读数，其系数中补次数的所有多项式均在 $\mathcal J_F$，矛盾。于是
$$
                    J^{a+1}\subset E_a\quad(a\ge0).                \tag{2}
$$

## 3　允许原始读数非零

置 $A'=(J^2)_d$。$\omega\in K_{nd}$ 固定，$H\in A'$ 任取。函数
$$
          t\longmapsto\int_{e_t}\frac{\omega}{(F+tH)^n}
$$
所有正次导数在零点为零，这是 (2) 的直接应用。故该读数在光滑参数部万有覆盖处处恒定，其常数可非零。回到 $F$，对任一单值作用 $T$，差 $(T-1)e$ 于是落在 $F^n$。单节点小圈的差像至多一维有理直线且属于纯重 $2n-1$ 部分，所以每个小圈固定 $e$。前份仿射基点支撑证明给 $\lambda|_{X\setminus W}=0$。若 $W$ 维数至多 $n+1$，其解消上只需常数和除子，原类有理代数。

## 4　可以怎样独立验证输入

对任一份 $F$ 与一组候选 $Q_i$，检验 $(Q_i)\subset E_n(e)$ 对相对提升 $e$ 是有限线性方程。也可由开集上的代数 de Rham 复形计算它们在 $H^{2n}(X\setminus Y)$ 中的张成；所需条件正是 $\lambda$ 在该张成同来自 $X$ 的中次类的交上消失。此处的消失用 $X$ 上原有的杯积配对，不需要把任意周期数近似为有理数。只测较小阶时，不得自动声称全部高阶均能延续。原类是否总能选择低秩的一份提升仍未解决。
