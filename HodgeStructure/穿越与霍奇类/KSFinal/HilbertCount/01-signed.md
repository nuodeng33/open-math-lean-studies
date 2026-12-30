# 点 Hilbert 概形的两个整系数级数

固定任意正偶次数的非常一般原始极化 K3 曲面 $Y$。令 $h_n,a_n$ 分别记 $Y^{[n]}$ 所有余维的有理霍奇总维数和其中代数类维数。这里 $n$ 是**同一曲面上的点数**，不是某个固定簇的幂次。

令 $P_n,Q_n$ 为[分拆分解](../Anchor/05-hilbert.md)中使用偶数、奇数份本原 $V$ 的霍奇空间维数。定义

$$
          H(q)=\sum_{n\ge0}(P_n+Q_n)q^n,\qquad
          D(q)=\sum_{n\ge0}(P_n-Q_n)q^n .
$$

若二十一槽行列式 $\delta$ 代数，则 $a_n=h_n=[q^n]H$。若它未代数实现，则由[任一非零奇槽词反向提取行列式](../Anchor/06-codimension.md)，有
$$
             a_n=P_n,\qquad a_n-\tfrac12 h_n=\tfrac12[q^n]D .
\tag{1}
$$
$P_n,Q_n$ 本身都是无条件的表示维数，计算它们不能判断哪种情形成立。

## 一　积分公式

记 $r=10$，$\varepsilon$ 取 $\pm1$。令 $F(q)=\prod_{k\ge1}(1-q^k)^{-1}$，以及
$$
   J(q,\theta)=
   \prod_{k\ge1}\frac{(1-q^k)^2}
                    {(1-q^k e^{i\theta})(1-q^k e^{-i\theta})}.
$$
在 $[0,\pi]^r$ 上取
$$
  d\mu_\varepsilon(\theta)=Z^{-1}
        \prod_{j=1}^r(1-\varepsilon\cos\theta_j)
        \prod_{i<j}(\cos\theta_i-\cos\theta_j)^2\,d\theta,\qquad
      Z=r!\pi^r 2^{-r(r-1)} .
$$
则 $H=H_+,D=H_-$，其中
$$
  H_\varepsilon(q)=B_\varepsilon(q)\int\prod_j J(q,\theta_j)\,d\mu_\varepsilon,
       \qquad B_+=F(q)^{24},\quad B_-=F(q)^{22}F(q^2).
\tag{2}
$$

证明使用固定 $V$ 的紧实型正交群，三份 Tate 方向逐点固定。按分拆展开，全部点数的迹级数为 $\prod_{k\ge1}\det(1-q^k g\mid \mathbb C^3\oplus V_{\mathbb C})^{-1}$。取特殊正交群的平均得到 $H$，先乘 $-1$ 于 $V$ 再作同样平均得到 $D$。用 [奇维特殊正交群的 Weyl 积分公式](https://aimath.org/~kaur/publications/u6.pdf#page=9)，正分支特征值有一枚固定的一及十对共轭相位，负分支有一枚固定负一并将角度换为 $\pi-\theta$。固定三份一与负一合并贡献 $F(q)^2 F(q^2)$，这就给出 (2)。两个测度的分母相同，可由下节的正交积分算出。紧实型不变量等于复代数群不变量。

## 二　十阶整数行列式

对 $j\ge0$ 设
$$
 t_j(q)=\sum_{k\ge1}(-1)^{k+1}q^{k(k-1)/2+jk},
 \qquad b_j(q)=t_j(q)-t_{j+1}(q).
$$
则
$$
     H_\varepsilon(q)=B_\varepsilon(q)
           \det\big(b_{|i-j|}(q)-\varepsilon b_{i+j-1}(q)\big)_{1\le i,j\le r}.
\tag{3}
$$

为验证 Fourier 系数，令 $g(z)=\prod_{k\ge1}(1-q^kz)^{-1}(1-q^k/z)^{-1}$。若 $c_j$ 是 $g$ 的 Laurent 系数，则 $c_{-j}=c_j$，并且
$(1-z^{-1})g(qz)=(1-qz)g(z)$。在共同收敛环域取系数得
$$
             (1-q^j)c_j=q c_{j-1}-q^{j+1} c_{j+1},\qquad j\ge1.
$$
由 $t_j=q^j(1-t_{j+1})$ 直接验证 $b_j$ 满足同一式。令 $z=1$ 归一化，$b_0+2\sum_{j\ge1}b_j=t_0+t_1=1$。每个 $q$ 次数下先由递推确定所有正 $j$ 的该阶项，再由归一化确定零项，故 $c_j=F(q)^2 b_j$。这正给出 $J$ 的 Fourier 系数。

正负两测度分别为半整数频率的正弦或余弦行列式的平方，频率 $i-1/2$。提出 $\sin(\theta/2)$ 或 $\cos(\theta/2)$ 后，余多项式关于 $\cos\theta$ 的次数为 $i-1$，首系数为 $2^{i-1}$。展开双行列式积分，归一后得到单变量 Gram 矩阵的行列式。利用正弦或余弦乘积化和差，正好出现 (3)。在 $q=0$ 用半整数频率的正交性得到上面的 $Z$。
