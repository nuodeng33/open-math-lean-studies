# 交错积分前后的标记列怎样同步转动

固定 $n$ 个四字母行，外代数记为 $\bigwedge(\mathbb R^n\otimes\mathbb R^4)$。$q_1,\ldots,q_6$ 是[主册外代数脚本](../nine_input.py) 中依次列出的二式，$q_i^2=2\epsilon_i p$，其中前三个 $\epsilon_i=1$，后三个 $\epsilon_i=-1$，$p$ 是一行顶次。作为一次空间上的斜矩阵时每个 $q_i$ 平方为负单位。置 $f=q_4$。$M_a$ 为成对反交换的实对称正交无迹行矩阵。

以 $L_B$ 表二式外乘，$\Lambda_B$ 表它的欧氏伴随，$D_M$ 表行导子。给定偶外形式 $W$，定义

$$
 \begin{aligned}
  K_{a,i}&=L_{M_a\otimes q_i}+\epsilon_i\Lambda_{M_a\otimes q_i},\\
  T_i&=\tfrac12(L_{I\otimes q_i}-\epsilon_i\Lambda_{I\otimes q_i})W,\qquad
  Y_a=-\tfrac12 D_{M_a}W .
 \end{aligned}
$$

要求以下有限等式成立。本组的四行输入由[71](./71-nine-target.py) 逐个外代数单项验证。

$$
 K_{a,i}W=0,\qquad K_{a,i}T_j=2\epsilon_i\delta_{ij}Y_a,
        \qquad K_{a,i}Y_b=2\delta_{ab}T_i .
$$

若改变行的实矩阵 $g$ 同时满足 $gM_ag^t=g^tM_ag=M_a$，则外乘及收缩各自与 $g$ 的作用交换。因而对整组 $W,T_i,Y_a$ 作同一代换后，上面三式仍成立。不需要在改变后的 $W$ 上重新定义 $T_i,Y_a$。

## 1　归一交错

令 $x,y,t$ 各为 $4n$ 个实一次字母，$f$ 也表 $I_n\otimes f$。对输入外形式设
$$
 \mathcal T(U,V)=\int_t U((t+x)/\sqrt2)\,V((t-x)/\sqrt2)
                                       \exp(t^t f y).
$$
积分取全部 $t$ 字母的顶次，取向沿用主册 631、613。令
$$
       Z=\mathcal T(W,W),\qquad
       C_i=\mathcal T(T_i,W),\qquad
       C_{6+a}=\mathcal T(Y_a,W).
$$
输出二式写作矩阵
$$
 P_i=\begin{pmatrix}q_i&0\\0&-\epsilon_i f q_i f\end{pmatrix},
 \qquad
 P_{6+a}=\begin{pmatrix}0&M_a\otimes f\\M_a\otimes f&0\end{pmatrix}.    \tag{1}
$$
对角块省略 $I_n\otimes$。前三正，余者负。负轴与正三轴交换，全部负轴彼此反交换，均平方为负单位。正三轴在两坐标组相同。还允许两个位置分别独立改变行坐标，带标记列取左输入上相应代换。第 72 份取 $n=4$ 和前两个 $M_a$。第三个 $M_a$ 只用来定义额外的 $P_9$，没有假定输入同时满足第三份 $K$ 等式。

## 2　直接把两种作用共轭

取上述 $K_{a,i}$。在两边输入中取左边的此算子减右边的此算子。经 $\mathcal T$ 它恰变成一个实一次矩阵的导子作用，矩阵是
$$
    G_{ai}=
    \begin{pmatrix}
         0&-M_a\otimes q_i f\\
          -\epsilon_i M_a\otimes f q_i&0
    \end{pmatrix}.
$$
核对号。令 $c$ 为逐字母外乘，$b$ 为左内乘，以列向量写。$J=M_a\otimes q_i$ 时外乘二式是 $c^tJc/2$，伴随为 $-b^tJb/2$。变量改换后两边的差是
$$
              c_x^tJ c_t-\epsilon_i b_x^tJ b_t .
$$
沿 $t$ 的 Fourier 运算将 $c_t,b_t$ 分别换成 $-f b_y,-f c_y$。前者由对 $y$ 内乘得到，后者由对 $t$ 分部积分得到。将 $b_x$ 与 $c_y$ 交换一次即得 $G_{ai}$。积分字母总数为偶，不额外翻号。

有 $G_{ai}=-\epsilon_i P_{6+a}P_i$。矩阵乘法给
$$
       G_{ai}P_j+P_jG_{ai}^t=
       \begin{cases}
       2\epsilon_i\delta_{ij}P_{6+a},&j\le6,\\
       2\delta_{ab}P_i,&j=6+b .
       \end{cases}                                                   \tag{3}
$$
故这些矩阵连同括号给出全部标记轴的旋李代数作用。亦可用 Clifford 关系 $P_jP_1^{-1}$ 核对。由开头三式，$Z$ 被每个导子杀掉，而 $C_j$ 各自按 (3) 变换。尤其 $[C_j]_0=0$。只要在二次上将 $C_1$ 验成一个标量乘 $P_1$，其余列及全部共同倍率就已确定。

若以右边为活动输入，第一、二位置的对调等价于对坐标 $x$ 取反，故第七、八轴多一负号。更一般地，作用同时施加在两边的带标记输入上时，两者分别按 (3) 及第七、八轴换号后的 (3) 变换。若 $[C_1]_2$ 的共同倍率还含一枚矩阵，且该矩阵与全部 $G_{ai}$ 交换，同一计算将它带到每枚输出列。
