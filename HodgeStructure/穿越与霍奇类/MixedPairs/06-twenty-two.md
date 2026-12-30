# 二十二个二次槽，完整的反射差与混合格

沿用[第五份](./05-twenty-one.md)，令 $a+b=22$。假设两种曲面都出现，第一位置为行。若所有位置来自同一种曲面，用[纯位置计算](../MixedSingle/04-twenty-two.md)即可。

## 一　先算反号整格

对第 i 位置，令 $T_{\widehat i}$ 是其余二十一个位置上[第五份式 (1)](./05-twenty-one.md)的未归一体积，$P_{\widehat i}$ 是该篇给出的模二代表。即使其余全是列，也仍用未归一版本。记
$$
       D^{(i)}=(-1)^{i-1}h_i T_{\widehat i},
       \qquad V=-\frac1{2sd}\sum_{i=1}^{22} k_i D^{(i)}.            \tag{1}
$$
这里 $D^{(i)}$ 和前面按块大小标号的 $D_q$ 是不同对象。对[第五份](./05-twenty-one.md)的同时反射 $\rho$，全部反号有理霍奇类正由二十二枚 $D^{(i)}$ 张成。它们有理无关，因为每一枚在极化线与超越子空间的分解中只在自己的位置使用极化线。

对两个位置 $i<j$，把其余位置的 $V_R$ 固定顺序展开。$\sum b_iD^{(i)}$ 在这两个双曲槽上的读数为
$$
        (-1)^{i+j-3}
                \bigl(b_i k_j h_i t_j - b_j k_i t_i h_j\bigr).
$$

代入 V 的系数后，去掉共同号，结果为
$$
                  s\,\frac{k_i}{k_j}e_i f_j
                        -s\,\frac{k_j}{k_i} f_i e_j .
$$
各系数都是 $1,s,s^2$ 或其负数，所以 V 整。每个行列对还给绝对值一的系数。

若 $\sum b_iD^{(i)}$ 整，取 $i=1$，比较两个 e 坐标得 $k_j b_1-b_j\in\mathbb Z$。再让 j 为列，比较 $e_1,f_j$ 坐标得 $d(sb_1+b_j)\in\mathbb Z$，故 $2sd\,b_1\in\mathbb Z$。原张量加上 $(2sd\,b_1)V$ 后所有系数都是整数，首系数为零。于是反号整格的基为
$$
                       V,\quad D^{(2)},\ldots,D^{(22)}.             \tag{2}
$$

## 二　为 V 配一份模二修正

若 s 奇，V 模二就是共同二十二维格的顶次体积，故全部完全匹配的和 Q 是它的模二代表，配对分别用 $\delta,\delta',\varphi$。

若 s 偶，取
$$
         Q=\sum_{|J|=|K|\ge1}
               \delta_M\delta'_N\,D_{|J|}(J,K),
$$
其中内部匹配 M、N 和对应剩余集合 J、K 如第五份。由[第一份](./01-scope.md)可知 $Q\in A_{\rm sat}$。下面核对它与 V 模二相等。

仍用第五份第二节的 $e_A,f_B,U,U',K_0$，在此处把任意位置间的 $q_R$ 记为 $Q_R$。由第一节的两槽展开，V 模二只剩行位置的一枚 e 和列位置的一枚 f，余下放 $V_R$。而每个 $D_q$ 模二只剩一条指定跨边给 $e_A\otimes f_B$ 及其它跨边给 $Q_R$，故
$$
        Q\equiv e_A\wedge f_B\wedge\operatorname{Pf}_{20}(K_0)
         = e_A\wedge f_B\wedge\operatorname{Pf}_{20}(Q_R)
         = e_A\wedge f_B\wedge V_R\pmod2 .
$$
中间一步用 $e_A\wedge U=f_B\wedge U'=0$。这正是 V 的读数。

## 三　完整的整基

$(1-\rho)$ 将全二次整霍奇格映入反号整格，核为 $A_{\rm sat}$。由 (2) 及前节，每个基向量都有一枚确定的整原像，故
$$
 \mathrm{Hdg}_{2,\ldots,2}= A_{\rm sat}
       \oplus\mathbb Z\,\frac{V-Q}{2}
       \oplus\bigoplus_{i=2}^{22}
          \mathbb Z\,(-1)^{i-1}h_i\,\frac{T_{\widehat i}-P_{\widehat i}}{2}.
$$
这里完整的算术只用二、s、d 的整数关系，未按素数种类跳过任何情形。若所有配对块和二十一个位置的整修正已经整代数，则由 (1) 可知最后额外的 $(V-Q)/2$ 在乘 $2sd$ 后整代数。这个倍率不能单靠以上等式约去。
