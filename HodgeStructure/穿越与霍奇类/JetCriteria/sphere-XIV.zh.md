# 球面上的霍奇类（十四）中维全部整格同时取遍，不再作局部化

**工作手证，待复核。** 设 $X^{2p}$ 与 $H$ 如 [XIII](./sphere-XIII.zh.md)。记 $\mathcal A\subset H^{2p}(X,\mathbb Z)$ 为整代数像。对每个充分大的 $d$ 可取同一张光滑 $D\in|dH|$，令 $U=X\setminus D$，写 $\mathcal A_U$ 为 $\mathcal A$ 在 $H^{2p}(U,\mathbb Z)$ 的像。则
$$
     \boxed{\quad\mathcal A_U=
        \{G^*\mathrm{cl}(P_1)\mid G:U\to M_p\text{ 正则}\}.\quad}           \tag{1}
$$
在 $H^{2p}(U,\mathbb Z)$ 自由商上选范数，记 $|\theta|$ 为其值。给 $\mathcal O(U)$ 任选一份固定有限代数生成元，按 XII 的最大坐标次数计，对所有 $0\ne\theta\in\mathcal A_U$ 同时有
$$
                \boxed{\quad \min_{G^*\mathrm{cl}(P_1)=\theta}
                        \deg G\asymp (1+|\theta|)^{1/p}.\quad}            \tag{2}
$$
这里 $M_p$ 的方程是 $x\cdot y=z(1-z)$，$P_1$ 是 $x=0,z=1$。从同一张 $U$ 出发，只需一份正则映射，既不用仿射丛替代，也不需任何进一步删点或分母。下文解释如何去掉 XI 的单位条件，这对不再删点是必要的。

## 一　清除不一定可逆的因子

取 XIII 中为一组整上同调生成元及任意额外指定的有限批 Chow 类准备的 $W_i,x_i,z_i$。于是 $I_i=(x_i)$ 两两互素，$x_i=0$ 横截，$z_i(1-z_i)\in I_i$，在 $V(I_i)$ 上 $z_i=1$ 的部分是 $W_i$。指定一批非零整系数，按负号将 $z_i$ 换成 $1-z_i$，以下以 $m_i>0$ 表示绝对值，$d_0=\max_i m_i^{1/p}$。未用位置略去。今后所有受控表达都指次数 $O(d_0)$，常数与整系数无关。

按 [IX](./sphere-IX.zh.md) 在每个 $x_i$ 上取给出原点局部长度 $m_i$ 的列 $f_i$ 及整数 $h_i=O(d_0)$。取 $h=\max h_i$，写
$$
       t_i=x_{ip},\quad u_i=1+t_i,\quad J_i=(f_i),\quad K_i=J_i+I_i^h .
$$
由 IX 第一节的原式，不需 $u_i$ 全局可逆就有
$$
              u_i I_i^h\subset J_i,\qquad
                     u_i^2 I_i^{2h}\subset J_i^2                       \tag{3}
$$
且对每个恰好 $h$ 或 $2h$ 次的生成单项式给出受控表达。$\sqrt{K_i}=\sqrt{I_i}$，在 $V(I_i)$ 的邻域 $u_i$ 已可逆，因而 $K_i=J_i$ 在该邻域成立。故 $K_i$ 恰给所需厚度，不含 IX 的非零根。

取固定 $e_i$ 模 $I_i$ 为一，模其它 $I_j$ 为零。令 $\epsilon_i=B_{2h}(e_i)$，$F=\sum_i\epsilon_i f_i$，$J=(F)$。按 XI 第二节，
$$
    F-f_i\in (I_i^{2h})^p,\qquad J\subset K_i.
$$
由 (3)，$u_i^2(F-f_i)$ 的每个分量都可以受控地在 $J_i^2$ 中表示。逐项提取一份 $f_i$ 的分量，得到
$$
                 u_i^2 F=M_i f_i,\qquad
                 M_i\equiv u_i^2\,1_p\bmod J_i .
$$
取 $b_i=\det M_i$，由伴随矩阵公式和行列式展开，
$$
                  b_i J_i\subset J,\qquad b_i\equiv u_i^{2p}\bmod J_i.
$$
所以 $u_i b_i K_i\subset J$。所有式子具有受控表达。

取固定指数的负二项式截断
$$
   c_i=\sum_{j=0}^{h-1}(-1)^j\binom{2p+j}{j}t_i^j,\qquad
                               a_i=c_i u_i b_i .
$$
则 $c_i u_i^{2p+1}\equiv1\bmod I_i^h$。这是在原点截断的恒等式，不需在 $U$ 上作逆运算。于是
$$
             J\subset K_i,\qquad a_i K_i\subset J,\qquad
                           1-a_i\in K_i .                              \tag{4}
$$
这三条正是 XI (3) 所需输入，第三条在 $J_i+I_i^h$ 下的表达也由上述二项式及行列式展开受控。

## 二　一枚方程表与全格

取 $w_i=B_h(z_i)$，则 $w_i(1-w_i)\in I_i^h\subset K_i$。不同中心用 $1=(1-\epsilon_i)+\epsilon_i$ 得 $a_i a_j\in J$，因为 $1-\epsilon_i\in K_i,\ \epsilon_i\in K_j$。与 XI 第二、三节相同，置
$$
                       z=\sum_i a_i w_i .
$$
有次数受控的表达 $F^t y=z(1-z)$，并有完整概形的恒等式
$$
           R/(J,1-z)\simeq\prod_i R/(K_i,1-w_i),\qquad R=\mathcal O(U).
$$
每份 $K_i$ 在 $x_i=0$ 的横截坐标上正是指定的长度 $m_i$。故逆像按原给定整权重读出
$$
             G^*[P_1]=\sum_i (\pm m_i)[W_i]\quad\text{于 }\mathrm{CH}^p(U),
                   \qquad \deg G\le C d_0 .
$$
负号因 $V(I_i)$ 的整体类为零。这里包含任意预先固定的有限批 Chow 类及其限制的整线性组合，不只包含最初选择的上同调生成元。还可在各 $m_i$ 的绝对值给定后固定 $F$，所有符号共同使用该列。

沿 $U\subset X$ 的定位给 (1) 的反向。$\mathcal A_U$ 有限生成，任意非零元素都可用上述固定表的整组合写出，系数绝对值 $\ll 1+|\theta|$，由自由部选基提升与挠部有限即得。这包含 $D$ 选定后出现的新关系，不需要在选 $D$ 前就知道限制群的最终整基。得 (2) 的上界。

## 三　不可超过的次数幂与实际保留方向

按 $|dH|$ 作嵌入，$U$ 是仿射图，任一预给的有限代数生成元都可写成固定次数的仿射多项式。对任意次数 $D_0\ge1$ 的正则表先沿靶作一般正交变换，再按 IX 第三节取 $P_1$ 的光滑预期维数逆像。其在 $X$ 的射影闭包次数 $\ll D_0^p$，由 Bézout 即得。按固定基取互补次光滑闭形式积分，闭包的实同调类范数也 $\ll D_0^p$。限制到 $U$ 是固定有限维线性映射，仍有同样上界。非零挠元至少要求一次，得 (2) 的下界。

最后，按光滑除子的 Gysin 正合列与弱 Lefschetz，
$$
  \ker\big(H^{2p}(X,\mathbb Q)\to H^{2p}(U,\mathbb Q)\big)
                        =[H]\,H^{2p-2}(X,\mathbb Q).
$$
因为 $H^{2p-2}(D)$ 都由 $X$ 限制给出，推出正是乘 $d[H]$。所以移动到这张 $U$ 时，在有理本原子空间上仍为单射。不能据此声称原簇整代数格到 $\mathcal A_U$ 仍为单射，或已知沿这个 Lefschetz 分解的投影有代数实现。
