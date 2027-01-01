# 平移六次式时直接写出一组有理四十一次原链

本份写出一批真正的原链并确定其能够直接消去的方向。用第 146 份的开部。令 $F$ 在非空 Zariski 开部上变化。对六次式方向 $G$，记 $f=F(1,x,y)$、$g=G(1,x,y)$。在 $K=\mathbb C(S^{21})$ 上有
$$
    \boxed{\quad
       d\Phi_G=
             \left(\sum_{i=1}^{21}\frac{g(x_i,y_i)}{f(x_i,y_i)}
                            -\lambda_F(G)\right)\Theta .
                      \quad}                                       \tag{1}
$$
这里 $\Phi_G$ 是实际的有理 $41$ 形式，只在单独各槽的分歧除子上容许极点。$\lambda_F$ 是下面通过有限维有理消元求出的线性泛函，满足
$$
         \lambda_F(F)=21,\qquad
         \lambda_F(F_X Z)=\lambda_F(F_Y Z)=0 .
$$
同时 $\lambda_F$ 是归一化行列式所需的对数微分的一份固定倍数。不能在 (1) 中把某个非零常数项直接留下而把变量项忽略。

## 一　六次式的有限线性消元

在三元仿射锥上记
$$
          \nu=dZ\wedge dX\wedge dY,\qquad
          E=Z\partial_Z+X\partial_X+Y\partial_Y,\qquad
          \Omega=\iota_E\nu .
$$
对 $k\ge0$ 及齐次式 $P$ 次数 $6k$，记
$$
                [P]_k=P\Omega/F^{k+1/2}.
$$
平方根取 $w$，因此这是一张在分歧开补上的反号二式。对齐次向量场 $A$ 的各系数取次数 $6k-5$、$k\ge1$，定义一式
$$
                 B_k(A)=-\,\frac{\iota_E\iota_A\nu}{F^{k-1/2}} .
$$
权为零且沿 $E$ 收缩为零，故也全局下降。由 Cartan 公式或直接在 $Z=1$ 取微分，
$$
           dB_k(A)=[\operatorname{div} A]_{k-1}
                                   -(k-1/2)[A(F)]_k .                \tag{2}
$$
这同时给出降极阶和对应的实际原函数。

取形式直和 $\bigoplus_{k=0}^5\mathbb C[Z,X,Y]_{6k}$，除去 (2) 右边的全部关系。维数至多二十一。确实按最高 $k$ 逐层降，剩余维数上界是 Jacobian 环在 $0,6,12,18,24,30$ 次的维数和。三份五次偏导构成齐次正则列，由光滑性及 Euler 公式见公共零点只有锥顶。因此 Hilbert 级数为 $(1+z+\cdots+z^4)^3$，六处维数分别是 $1,19,1,0,0,0$。

由第 146 份，$[X^j Z^{24-j}]_4$ 的上同调类已给二十一维基，故本商恰是二十一维，且上述二十一份为基。这证明以下每一个线性方程组可解，无需数值求近似的论断。求矩阵 $A_G$ 与一式 $\eta_{j,G}$ 使
$$
       [G X^j Z^{24-j}]_5
                  =\sum_{u=0}^{20} A_G(u,j)\,\alpha_u+d\eta_{j,G}.
                                                                    \tag{3}
$$
具体将 $G X^j Z^{24-j}$ 放在最后一层，用上述二十一列和 (2) 中仅一枚坐标取单项式向量场的列作 Gaussian 消元。按关系列的同一系数相加 $B_k(A)$ 即是 $\eta_{j,G}$。矩阵 $A_G$ 唯一，且在 $F$ 的参数域上按有理函数计算。亦可任取一致非零子式作为工作开部，得到对 $G$ 线性的 $\eta_{j,G}$。

## 二　外幂给出实际原链

把 $\Theta$ 写成交替和。对每一项分别在每一槽将对应 $\alpha_j$ 替换为 $\eta_{j,G}$，其它二式原样保留，取所有结果的带号和为 $\Phi_G$。因为每槽的二式都闭，且形式次数为偶，没有额外的微分符号。由 (3) 及顶外幂的一阶作用为迹，得到 (1)，其中
$$
                            \lambda_F(G)=\operatorname{tr}A_G .
$$
$G=F$ 时矩阵为恒等。若 $G=F_Y Z$，在 $Z=1$ 上因分子 $x^j$ 不含 $y$，原二式直接为 $y$ 微分，$A_G=0$。若 $G=F_X Z$，对 $x$ 求导再按分部积分，得到
$$
                        A_G(u,j)=\tfrac{2j}9\,\mathbf1_{u=j-1},
$$
故迹也为零。在这两个例子里用 $x$ 或 $y$ 的仿射平移，等价地在 (2) 取相应齐次向量场，故无无穷远残项。

## 三　与绝对提升的联系及精确常数

记 $H(F)$ 为二十一份本原二式类在二次交配对下的 Gram 阵。它在上述开部非退化。参数导数固定 $x,y$，令 $\partial_G w=g/(2w)$，则
$$
                 \partial_G\alpha_j=-\tfrac92 [G X^jZ^{24-j}]_5 .
$$
开补在底方向可沿这一导子提升，因分歧已经删去。由 Gauss–Manin 联络的微分描述（见 [Katz–Oda](https://www.its.caltech.edu/~matilde/GaussManinKatzOda.pdf)），(3) 即给出一次变化矩阵 $-\tfrac92 A_G$。杯积及迹配对水平，故
$$
        \partial_G\log\det H(F)=-9\lambda_F(G),\qquad
        \partial_G\Theta=-\tfrac92\big(d\Phi_G+\lambda_F(G)\Theta\big).
$$
在选取 $\sqrt{\det H}$ 的代数二盖上，有精确公式
$$
      \partial_G\left(\frac{\Theta}{\sqrt{\det H}}\right)
                     =d\left(-\frac{9\Phi_G}{2\sqrt{\det H}}\right).
                                                                    \tag{4}
$$
这直接写出主册第 1247 份绝对提升在一阶参数微分上的原链，不等于把绝对链的所有更高层分量都消掉。路线利用了行列式的单一水平性，未要求先有行列式循环。

任意由 (1) 的右边作**常系数相加**都不可能只剩非零常数倍的 $\Theta$。若 $\sum_i g(x_i,y_i)/f(x_i,y_i)$ 为常数，因各槽独立，$g/f$ 本身只能为常数，此时 $\lambda_F(G)$ 恰刚好抵消。也可由这些原链只在单槽上有极点和第 147 份得到。用变量系数相加时还须计算这些系数的微分，不能把 (4) 当作已经找到了 (1) 左边等于 $\Theta$ 的原链。
