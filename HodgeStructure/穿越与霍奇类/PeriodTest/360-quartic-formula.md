# 360　让两枚根重合，三次矩阵直接给回一张原环单位表

[346](./346-three-matrices.md) 取 $\mu=\lambda^2$，于是 $y=\lambda^2 x$，$d_4=d_6=\lambda x$。这时原三次盖可以不用。先给出一个适用于更一般三次矩阵的原环运算，然后写出这组参数下的全部公式。

## 一　一次余因子

设在 [345](./345-binary-pencil.md) 的三次表中，$d_4=d_6=\beta$，且
$$
     M=\begin{pmatrix}U&V\\W&-U\end{pmatrix},
       \qquad
     U^2+VW=\Phi(t+\beta)^2 P_4(t),\quad
           P_4(t)=\prod_{i=1,2,3,5}(t+d_i).
$$
假定 $V(-\beta)$ 为单位，取 $r=-U(-\beta)/V(-\beta)$，则 $U+Vr$ 可除以 $t+\beta$。令
$$
                N=\frac{U+Vr}{t+\beta},\qquad
                L=\frac{W-2rU-r^2V}{(t+\beta)^2}.
$$
二者在原环就是多项式，次数至多二、一。确实
$$
      (U+Vr)^2+V(W-2rU-r^2V)=\Phi(t+\beta)^2P_4(t),
$$
且 $V$ 模 $(t+\beta)^2$ 可逆。故 $N^2+VL=\Phi P_4$。

只要 $L$ 的常数项是单位，写 $L=a t+b_0$，取 $\theta=-a/b_0$。对上式作四次倒序代入 $\theta$，即得到
$$
                 \Phi\prod_{i=1,2,3,5}(1+d_i\theta)
                             =N_{\rm rev}(\theta)^2 ,
$$
其中 $N_{\rm rev}$ 按二次倒序。这里不必对 $a$ 或 $\theta$ 作除法。正是 [359](./359-quartic-descent.md) 要求的原环结果。

对 346 的矩阵，上述两个单位自动具备。代入每个标记点，由该页第二节，$V(-\beta)=-sp,\ r=0,\ L=sp$。这已证明本页开头的断言。

## 二　一份不用多项式除法的公式

取 346 中的 $p,b,D,L$，本节 $L$ 专指该页的标量。置
$$
 \begin{aligned}
     g&=L/b,\quad \beta=\lambda x,\quad e=D+\beta,\quad k=1+ge,\\
     a&=ke+\beta,\qquad
         b_0=k(b+u e)+\beta(x+y-z+u),\qquad
                    \theta=-a/b_0 .
 \end{aligned}
$$
$k,b_0$ 在 $Z$ 上分别为一及 $p$，都可逆。则
$$
     r_i=1+d_i\theta,\quad
          r_i|_Z=1,\quad
      \sum_i r_i A_i=0 ,\qquad \Phi\prod_i r_i\ \text{为实际平方}.
$$

核对这份公式。取 $v=(k,-\beta)^t$，用 346 四张矩阵依次从右往左算，最右矩阵送 $v$ 到 $(p/b)(1,e)^t$，右侧第二张添上 $t+\beta$ 这个因子。四张算完得
$$
      Mv=s(p/b)(t+\beta)(N_1,N_2)^t
$$
其中
$$
           N_1=(t+x-z)(t+y-z)+b+(t+\beta)e,\qquad
           N_2=(t+u)(b+(t+\beta)e).
$$

直接相乘可得
$$
                     kN_2+\beta N_1=(t+\beta)(a t+b_0).
$$
前两阶由定义，常数项也可由第一节的二次整除推出。事实上 $M(-\beta)$ 的右上元是单位而 $M(-\beta)v=0$，所以 $v/k$ 恰是第一节的向量 $(1,r)^t$。于是在第一节 $N=s(p/b)N_1/k$，其 $L$ 为 $s(p/b)(at+b_0)/k^2$。故完整平方根为
$$
       \frac{s p}{bk}\left((1+(x-z)\theta)(1+(y-z)\theta)
                         +b\theta^2+(1+\beta\theta)e\theta\right)
                    (1+\beta\theta)
                   \prod_{\rm pair}(1+h_j\theta).
$$

## 三　所有单次配对均不通过的例子也能回到原环

取 [347](./347-unpaired.md) 相同的局部环，将参数改为 $\lambda=2,\ \mu=4$，即
$$
 \begin{aligned}
        a_*&=A_1+2A_4+4A_3+2A_6,\\
        w&=A_1+A_3+A_5,\qquad h=A_2-A_5,\\
   \Phi^{-1}
        &=1-\frac{R(1+w^2R)}{4(1-hwR)^2}\,
                      a_*\big[a_*-w(1-hwR)\big].
 \end{aligned}
$$
在任意分成四十五对的商上，$a_*$ 的一只有一份，$w$ 的一有三份，$h$ 的正负一各有一份，所以三者都非零。乘去平方 $4(1-hwR)^2$ 后，对 $R$ 的三次项系数恰为 $-a_*hw^4\ne0$。故对每种配对取该商后，$\Phi$ 都仍非平方。原表的全部单次配对检验失败。

另一方面，按 346 第三节置 $z=a_*,\ x=w(1-hwR),\ y=4x,\ p=4(1-hwR)^2/R,\ s=1$，各 $h_j=0$。则本页第二节给出真实单位，乘积平方式在原环严格成立。这是局部模型的构造，原双平面上的几何输入还需另取这组参数。
