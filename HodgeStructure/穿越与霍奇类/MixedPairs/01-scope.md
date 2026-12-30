# 任意两种槽数的带号整基

这一组把[一份末槽](../MixedSingle/01-range.md)的积推广到 $S^a\times S'^b$。先逐个计算最多二十二个二次位置的整霍奇格。可以有任意多的其它位置。以下不预设四槽类 $\eta$ 或任何一般行列式的代数性。

## 一　问题范围

固定 [rStation 132 第 8.3 节](https://rstation.ai/api/v1/papers/hodge_conjecture_132/versions/1/download) 的 K3 配对，亦即 [rStation 135 v2](https://rstation.ai/problems/hodge_conjecture/papers/135) 研究的同一配对。令 $s\ge2,d\ge1$。两份二阶整格均为 $U\perp R$，U 有双曲基 $e,f$，$R=U^2\perp E_8(-1)^2$，低次数曲面的相应记号加撇。极化与本原位置为
$$
 h=e+s^2df,\quad t=e-s^2df,\qquad
 h'=e'+df',\quad t'=e'-df'.
$$
各曲面的代数格仅由其极化生成，超越有理霍奇自同态域为 $\mathbb Q$，$t\mapsto st'$、$R\to R$ 恒等给出霍奇等距 $\iota$。以下把 S 的位置称为行，$S'$ 的位置称为列。行列在每个张量中都有固定标号。

记 $q_R$ 为 R 交型的逆张量。两行、两列、行列间的三种普通配对各为
$$
 \delta=e\otimes f+f\otimes e+q_R,\quad
 \delta'=e'\otimes f'+f'\otimes e'+q_R,\quad
 \varphi=e\otimes f'+s^2f\otimes e'+s q_R .
$$

固定一个全二次分量，本文用 a、b 计实际进入该分量的行列数。记 A 为在互不相交的位置上取上述配对，其它行列各放相应极化的全部整张成。每个两槽配对格由相应的逆交型或 $\varphi$ 及极化乘积生成，见[一份末槽的整格计算](../MixedSingle/02-matching.md)。每个位置要恰收二次，故 A 也正是普通二槽子环在该分量上的像。记 $A_{\rm sat}$ 为它在完整整张量格中的饱和。

对 $a+b\le22$，依[正交不变量的有理分解](../MixedSingle/01-range.md)，整霍奇格在少于二十一槽时恰为 $A_{\rm sat}$。在二十一、二十二槽时还需加入行列式部分。

## 二　两族整张量

取 q 枚列。第一族还取 q 枚行；第二族多取一枚行，记
$$
 \begin{aligned}
   D_q&=\frac{1}{s^{q-1}}\det\bigl(\varphi_{ij}\bigr)_{1\le i,j\le q}
                      && (q\ge1),\\
   E_q&=\frac{1}{s^q}\det\bigl(\varphi_{i1},\ldots,\varphi_{iq},h_i\bigr)_
                              {1\le i\le q+1} && (q\ge0).
 \end{aligned}                                                     \tag{1}
$$
这里的行列式按置换展开，每项的各因子都在互不相交的位置上，最后按原有标号重排。$E_0=h$。这些记号适用于任意有序行列子集。特别地，
$$
               D_1=\varphi,\qquad E_1=\xi_s,\qquad D_2=\eta .
$$

$E_2$ 在三行两列上等于
$$
     \frac1{s^2}\sum_{(i,j,k)=(1,2,3),(2,3,1),(3,1,2)}
                (\varphi_{i1}\varphi_{j2}-\varphi_{i2}\varphi_{j1})h_k .
$$
列下标 1、2 与行下标 1、2 在不同曲面上。

(1) 的全部张量都整。事实上令
$$
                  G=q_R+s f\otimes t',\qquad
                     \varphi=h\otimes f'+sG .                     \tag{2}
$$
在第一种行列式中，取两列以上的 $h\otimes f'$ 项时，交换两列所选行位置，张量不变而符号相反，故贡献为零。每个留下的项至少含 $q-1$ 份 G，因而有 $s^{q-1}$ 因子。第二种行列式预留了一枚 h 列，故只能每列都取 G。这也给出 $E_q=\det(G,h)$ 的整表达式。这里 G 的两项没有被当作各自的霍奇类。

## 三　结论与算例

对任意 $a+b\le22$，$A_{\rm sat}$ 有一份整基，由普通内部配对 $\delta,\delta'$、除子以及 (1) 两族张量的不交外积组成。[第二份](./02-words.md)给出排列选择，[第三份](./03-basis.md)证明精确的分母与整基。对每枚基张量，把它含有的 $D_q$ 计 $q-1$，$E_q$ 计 q，总和为 m。则 $A_{\rm sat}/A$ 恰为逐枚基张量贡献一份 $\mathbb Z/s^m$ 的直和，$m=0$ 项忽略。

例如两行两列时得到 $(\mathbb Z/s)^3$。加上两种不同位置的 $\xi_s h'$ 后，恰剩由 $\eta$ 生成的一份 $\mathbb Z/s$。三行两列时得到 $(\mathbb Z/s)^8\oplus\mathbb Z/s^2$。关于两列时哪些项确实需要额外几何输入，见[第四份](./04-two-columns.md)。

[第五份](./05-twenty-one.md)与[第六份](./06-twenty-two.md)给出行列式部分。它们分别是秩一、秩二十二的整直和补，连同模二修正的精确表达式一起给出。这里是 Hodge 格的基，不等于每枚基向量都已用代数循环实现。
