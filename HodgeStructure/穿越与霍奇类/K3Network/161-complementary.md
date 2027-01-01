# 含系数的互补长度可以保留每一张底支撑

保持[159](./159-jacobian-point.md)的一般曲线与 $P,n,\kappa$。取 $\ell\le n$，记
$$
      A_\ell=\left(Ra_{\ell*}P^{\boxtimes\ell}\right)^{\rm sgn},
       \qquad
      a_\ell:C^\ell\longrightarrow\operatorname{Pic}^\ell C ,
$$
包括 $A_0$ 为零点处的单位点层。令 $b$ 是从 $\operatorname{Pic}^{n-\ell} C$ 到 $\operatorname{Pic}^{\ell} C$ 的映射 $L\mapsto\kappa-L$。则在普通有理可构造导出范畴中
$$
           \boxed{\qquad A_{n-\ell}\simeq b^*\mathbb D A_\ell .
                    \qquad}                                        \tag{1}
$$
$\mathbb D$ 为 Verdier 对偶。若 $P$ 自对偶，将它的对偶识别代入后即 $A_{n-\ell}\simeq b^*A_\ell$。这里已给 $A_n$ 的一点纤维选了非零向量。所得到的整体对应在全局上同调中是用这一枚行列式和自对偶型作通常互补外幂配对。选向只影响共同非零常数。

## 一　判明外幂真的终止

用基点识别各 Picard 空间为同一张 Jacobian $J$。在其上用沿加法适当直像的卷积，令 $A$ 是 $P$ 沿 Abel 映射的直像。则 $A_\ell=\bigwedge^\ell A$，这里外幂在卷积意义下。第 159 份已得 $\bigwedge^n A$ 是 $\kappa$ 的一维点层。还需证明
$$
                      \bigwedge^m A=0\qquad (m>n).                   \tag{2}
$$
取任意秩一角色扭时，(2) 的左侧只有零上同调，因为单槽 $H^0$ 恰为 $n$ 维且其余消失。[同一条局部无环性定理的严格不等式部分](https://arxiv.org/pdf/2312.07776#page=25)保证这次直像在完整的 $J$ 上局部常值，有限系数到有理系数的比较同第 159 份第二节。分解定理遂将其分成秩一角色的移位。任何一项的逆扭都给出非零上同调，矛盾。故确有 (2)。这里没有使用任意可构造复形上角色扭检测的保守性。

## 二　互补配对

回顾所用范畴结构。$D^b_c(J,\mathbb Q)$ 有界可构造范畴带卷积，是有理幂等完备对称张量范畴。单位是零点层。对任一 $B$，其卷积对偶为 $B^\vee=(-1)^*\mathbb D B$。这一点可以直接从随伴看出。记 $m$ 为加法，$p_1,p_2$ 为投影。和与一个投影组成 $J^2$ 的自同构，于是
$$
    R\mathcal H om(p_1^* B,m^! H)=p_1^*\mathbb D B\otimes m^*H
$$
是外积的对偶公式在该自同构下的写法。沿 $p_2$ 推下，再写 $y=(-x)+(x+y)$，得到
$$
                \operatorname{Hom}(B*D,H)
                     =\operatorname{Hom}(D,B^\vee*H).
$$
这里所有群运算的直像适当，随伴兼容任意另一个卷积因子，给出刚性。全局上同调为对称张量函子，目标使用分次交换；故 $A$ 的范畴迹为 $n$，因为 $\operatorname{End}(\mathbb Q_0)=\mathbb Q$ 且全局上同调的迹为 $n$。

由 (2)，这是正有限维对象。用 [Kahn 引理 3(a)](https://arxiv.org/pdf/math/0606424#page=4) 的外幂对偶，得
$$
               A_{n-\ell} \simeq A_\ell^\vee*A_n .
$$
其配对是外乘到最高外幂。代入点层后，卷积只作平移，得到 (1)。若 $P$ 自对偶，用适当直像交换 Verdier 对偶，外积和交替投影亦与之交换，得第二个识别。这里正有限维对象是**曲线层推到 Jacobian 后的卷积对象**，不是在断言曲面本身的 Chow 动机有限维。

## 三　对普通类及其闭支撑的含义

若在第 159 份第四节的曲面情形，以曲面交型决定自对偶，就有 $A_\ell$ 的全局零次为 $\bigwedge^\ell H^2(X)^-$。上节自对偶在此给每个槽的交型，因为整体移位是二且每槽反号只有二次。故 $\ell$ 次与 $n-\ell$ 次的互换正是先按交型升降再同顶外幂相配。若 $Z\subset\operatorname{Pic}^\ell C$ 为任意闭集，并令 $\alpha,\beta$ 是在上述同构下对应的两份全局类，则
$$
      \alpha|_{X^\ell\setminus a_\ell^{-1}(Z)}=0
       \quad\Longleftrightarrow\quad
      \beta|_{X^{n-\ell}\setminus a_{n-\ell}^{-1}(\kappa-Z)}=0 .       \tag{3}
$$
这里与后文用 $a_j$ 也记 $X^j\to C^j$ 后的复合。因为 (1) 是整张底上的同构，限制至任意配对开部仍为同构。换层与交替投影在这些开部也都有效，故 (3) 测量的是两份实际普通类，不是只测一个商。

特别地，记 $W_\ell(C)$ 为 $\ell$ 点 Abel 像。$A_\ell$ 的支撑在 $W_\ell(C)$ 内，因此 **$A_{n-\ell}$ 在 $\kappa-W_\ell(C)$ 外整份为零**。若 $\ell\le g$，一般 $\ell$ 点的线丛仅有一个有效代表，且可取各点互异、避开坏点。理由是一般 $\ell$ 点对全纯一次形式给独立求值条件，逐点避开剩余非零形式的有限零点即可，再用 Riemann–Roch。故在这个开部，$A_\ell$ 的纤维为 $r^\ell$ 维的一次群系数张量，放在通常上同调的 $-\ell$ 次。因为有序化的 $\ell!$ 份在置换下自由传递，取交替正留一份。由此 $\kappa-W_\ell(C)$ 是 $A_{n-\ell}$ 的准确支撑闭包。
