# 椭圆辅助曲线（二十四）让来源本身支付线性体积，与响应映射次数无关

**工作手证，待复核。** 仍用 W1421 的任意固定共同弧 $\gamma_z$。对每一份光滑连通射影参数 $S$，任意态射 $f:S\to G$ 及其上一条形式弧 $\sigma$，设
$$
                       f(\sigma(t))\equiv \gamma_z(t)\pmod{t^m}.
$$
甚至不要求 $f$ 在一般点有限。设 $k=\dim S<g+1-v$，其中 $v=\operatorname{trdeg}_\mathbb C\mathbb C(z)$。取任一很丰沛 $A$，则
$$
        \boxed{\quad
          m\le C_H e\int_S\big(K_S+(k+2)A\big)^k .\quad}              \tag{1}
$$
常数仅用 $g,k$ 和对数的代数闭包 $H\subset\mathbb A^a$，$e$ 如 XIV。若只要求 $k<g+1-u$（$u$ 是对数复秩），可取只依 $g,k$ 的常数。特别当 $K_S$ 丰沛时，
$$
                     \boxed{\qquad m\ll_{g,k,H} e\, K_S^k .\qquad}   \tag{2}
$$
这里不限制 $S$ 的射影环境维数，也不把 $f$ 的次数、它在中心的分歧或辅助群的高度计入右端。对固定 $q_0\ne 0$ 的 $[q_0]\gamma_z$ 也成立，可把 $H$ 替换成相应的标量倍数。

## 一　一份内在消失估计

设 $Y$ 光滑连通射影，$\dim Y=n$，取很丰沛 $L$，要求 $L-K_Y$ 全局生成。固定 $\tau$ 为 $Y$ 上过 $o$ 的一条形式弧，$\eta_i$ 为有限批 $L^b$ 扭的一形式，$b$ 非负整数。假设

* $\tau^*\eta_i$ 的阶都至少是 $m-1$。此处将扭线丛取任意形式标架，阶数与选择无关。
* 对**每个**过 $o$ 的不可约约化 $V\subseteq Y$，存在一份正则一形式 $\omega$，在 $V$ 的函数域里经限制后落在 $\eta_i$ 的线性张成中，且 $\operatorname{ord}_t\tau^*\omega\le e-1$。允许按 $V$ 选 $\omega$。限制到 $V$ 后的一形式按 $\mathbb C(V)/\mathbb C$ 的 Kähler 微分解释，线丛亦在泛点平凡化。

则
$$
                            m\ll_{n,b} e\, L^n .                    \tag{3}
$$
这不需要 $\tau$ 稠密。特别所有的 $\omega$ 都可以来自代价不计入右端的某一代数映射。

对闭子簇 $V$ 记 $m_V$ 为 $\tau$ 通过它的长度截到 $m$。过 $o$ 的零维约化簇只能容许 $m_V\le e$，因为它的全部坐标到该阶恒定，正则一形式的拉回至少有 $m_V-1$ 阶。写 $\Delta_V=\int_V L^j$，$j=\dim V$。

取充分大的固定 $Q>1$，置
$$
                   B_j=Q^{n-j},\quad
                   A_0=1,\quad A_{j+1}=B_j A_j .
$$
在一切不可约约化闭子簇 $V\subseteq Y$ 上选出使
$$
                  R_0=\max\frac{m_V}{\Delta_V A_j}
$$
达到最大值的一枚 $V$。取值确能达到，因为分子为 $0,\ldots,m$ 的整数，固定分子及维数后分母仅需取最小者。且 $R_0>0$，因为 $m_Y=m$，故选出的 $V$ 过 $o$。对任一包含 $V$ 的较大不可约簇 $W$，由 $m_W\ge m_V$ 有
$$
                    \Delta_V\le(A_{\dim W}/A_j)\Delta_W
                                  \le B_j^{\dim W-j}\Delta_W .
$$

## 二　让极大值所在簇产生一份受控的除子

若 $j>0$，由 [XXIII](./elliptic-XXIII.zh.md)，存在 $T\ll_n B_j$ 和 $n-j$ 枚 $L^T$ 截面 $f_1,\ldots,f_{n-j}$，在 $V$ 上为零，微分在一般点张满余法空间。若 $V=Y$，此表取空。

固定 $s\in H^0(Y,L)$ 且 $s(o)\ne0$，将 $df_i$ 换成全局扭一形式
$$
                \lambda_i=s^{T+1}d(f_i/s^T)
                              =s\,df_i-Tf_i\,ds
                         \in H^0(Y,\Omega_Y^1\otimes L^{T+1}).
$$
取在 $V$ 上的微分中极大无关的 $\eta_1,\ldots,\eta_h$。令
$$
                      B=\bigwedge_i\lambda_i
                                      \wedge\bigwedge_{l=1}^h\eta_l .
$$
在 $Y$ 的余切限制到 $V$ 的一般点处，$B\ne0$，而 $B\wedge\omega=0$，后一式指该环境张量的所有分量为零。确实，限制到 $\Omega^1_{\mathbb C(V)/\mathbb C}$ 的核恰为所取余法空间。

令弧速度收缩 $B\wedge\omega$。每份 $\lambda_i$ 收缩后至少有 $m_V-1$ 阶，每份 $\eta_l$ 收缩后至少有 $m-1$ 阶，而 $\omega$ 收缩后阶数至多为 $e-1$。故 $B$ 的局部分量沿 $\tau$ 全有至少 $m_V-e$ 阶。

用 $j-h$ 枚 $\Omega^1_Y\otimes L^2$ 的全局截面补足 $B$ 成顶外积，在 $V$ 上仍非恒零。这样的截面足够，因为 $L$ 很丰沛，任意两截面 $s_1,s_2$ 所给的 $s_1ds_2-s_2ds_1$ 便已生成 $\Omega^1_Y\otimes L^2$。再乘一枚 $L-K_Y$ 在 $o$ 非零的截面，得到
$$
               F\in H^0(Y,L^R),\quad
               R=1+(n-j)(T+1)+hb+2(j-h).
$$
它沿弧仍有至少 $m_V-e$ 阶，在 $V$ 上非恒零。

## 三　奇异中间分量的接触不会丢失

在 $V$ 的局部环 $\mathcal O_{V,o}$ 内，$F$ 的一份局部表达属于该环对正规化的导子。可取 $Y$ 的仿射开邻域平凡化 $L$ 和 $K_Y$，嵌入某 $\mathbb A^M$。在 $o$ 处取 $M-n$ 枚梯度独立的 $Y$ 的方程，提升 $f_i$ 为环境多项式。上述 $F$ 限到 $V$ 后含有全部 $df_i$ 的外积，因 $f_i$ 自身在 $V$ 上为零。再楔入 $Y$ 的那些方程的微分，只相差一个局部单位和线丛平凡化。于是 $F$ 在局部属于这 $M-j$ 枚环境方程的最高 Jacobian 子式理想。按 [XIV 第三节](./elliptic-XIV.zh.md) 的差商迹证明，该理想确实进入导子，此步不对 $M$ 施加任何大小要求。

把 $F|_V$ 拉到正规化取零除子并推回，得到 $\sum a_i V_i$。则
$$
            \sum a_i\Delta_{V_i}=R\Delta_V,\qquad
                      m_V-e\le 2\sum a_i m_{V_i}.                   \tag{5}
$$

首式为投影公式。若某个 $m_{V_i}=m$，第二式已够。否则对经 $o$ 的各分量取局部方程，消失于该分量并沿弧有恰好 $m_{V_i}$ 阶。取各方程按 $a_i$ 次幂相乘得 $P$。则 $P/F$ 在局部正规化上正则，因为在每个素除子处都无极点。由导子 $P^2/F$ 在原局部环也正则。把它提回 $Y$ 的局部函数 $J$，则 $P^2-FJ$ 沿弧至少有 $m_V$ 阶。由 $F$ 的阶即得 (5)。

现在 $R\le C(n,b) B_j$。按 $R_0$ 的极大性有
$$
                 m_V-e\le 2R_0 A_{j-1}R\Delta_V
                                \le \frac{2C(n,b)}Q m_V.
$$
取 $Q>4C(n,b)$ 即有 $m_V\le2e$。若 $j=0$，已知 $m_V\le e$。故 $R_0\le2e$，代入 $m_Y=m$ 得 (3)。这种做法不要求某个 $V_i$ 还是先前那批式子再添一式所给的分量。即使它落在另一个更大的分量上，最大值的比较仍适用。

## 四　回到同一条共同弧

取 $H$ 射影闭包的光滑射影解消 $\widetilde H$，使其在某稠密开部同构，并由适当性把 $z(t)$ 提到它上面，记为 $\widetilde z(t)$。每个仿射坐标 $T_\nu$ 在中心附近正则。取
$$
  Y=S\times\widetilde H,\qquad \tau=(\sigma,\widetilde z),\qquad
  L=L_S\boxtimes L_H,\quad L_S=K_S+(k+2)A .
$$
这里 $L_H$ 是一份固定很丰沛丛使 $L_H-K_{\widetilde H}$ 全局生成。$L_S$ 很丰沛且 $L_S-K_S$ 全局生成。确实 $K_S+(k+1)A$ 由 Kodaira 消失及正则性全局生成，再加 $A$ 即很丰沛。

在 $Y$ 上采用
$$
              \eta_{i\nu}=f^*\omega_{i\nu}-dT_\nu,\qquad
              \omega_c=\sum_\nu c_\nu f^*\omega_{1\nu},
                         \qquad 0\ne c\in\mathbb Q^a .
$$
对 $\eta$ 乘同一枚固定次幂 $L^b$ 的截面清去极点，且保持它在 $o$ 处为单位。所需 $b$ 只用 $H$ 及 $L_H$，取包含所有极点及其阶数的有效除子 $P_H$，使 $L_H^b(-P_H)$ 全局生成即可，另在 $S$ 因子取一枚中心非零截面。

可设 $m>e$。各 $\eta$ 沿弧消失至至少 $m-1$ 阶，每份 $\omega_c$ 沿弧有至多 $e-1$ 阶。对任一过 $o$ 的不可约约化子簇，若 $\omega_c$ 在函数域上均不落于 $\eta$ 的张成中，在光滑开部照 XIV 第一节的方法选一份同时避开所有有理行的初速，积分出一条消去全部 $\eta$ 的实际形式弧。沿此弧取 $f$ 的群坐标和 $T_\nu$，各自平移到原点。它们成为另一组共同指数与对数，对数有理独立。按 W1421 第二节，联合超越度至少 $g+1$，但 $\dim Y=k+v<g+1$，矛盾。

故 (3) 适用于这些数据。因为
$$
                    L^{k+v}=\binom{k+v}k L_S^k L_H^v,
$$
得 (1)。若只需 $k<g+1-u$，取 $Y=S$，直接使用 XIV 第五节的恒定复线性消去形式，则 $b=0$，不再涉及 $H$。

最后若 $K_S$ 丰沛，在 (1) 中取 $A=m_0(k)K_S$，由 [Demailly，第 16.8 推论](https://www-fourier.univ-grenoble-alpes.fr/~demailly/manuscripts/hodge-ams.pdf) 可取 $m_0(k)=\binom{3k+1}k+4$。这证明 (2)。

## 五　量级确可达到

对任意 $r,a,u,v$，取 [XVII](./elliptic-XVII.zh.md) 的固定弧和那一页的光滑完全交，$D_*=g+1-v$。对每个 $1\le k<D_*$，它在固定 $D_*$ 维的 $W'$ 内由 $D_*-k$ 枚 $l$ 倍很丰沛截面给出，$l\asymp m^{1/D_*}$。其典范丛由伴随公式为
$$
                      (K_{W'}+(D_*-k)lL')|_S .
$$
$W'$ 是一条正属曲线和阿贝尔簇的积的平移，故 $K_{W'}$ nef。所得 $K_S$ 丰沛，且顶自交 $O(l^{D_*})=O(m)$。因此在允许任意典范丰沛光滑来源、任意代数映射时，最小 $K_S^k$ 的增长恰为线性。

式 (3) 是这份证明中不依赖椭圆曲线的部分。它只用有限批低扭一形式的高阶消失，以及**子簇逐一**给出的依赖关系，关系本身允许随子簇变化。
