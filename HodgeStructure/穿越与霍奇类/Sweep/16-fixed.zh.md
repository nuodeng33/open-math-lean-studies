# 从交换不变的实际循环取回一个低一半维数的循环

本页直接在任意光滑复射影簇上造代数循环。输入是有几何交换作用的一个循环，测试向量可以是没有代数代表的上同调类。由于固定点公式给整数代表，本页的结论既能产生新的有理方向，也可检出有些看似对称的平方实际上不能按整系数在交换下实现。没有假定给定霍奇类可以直接用代数循环实现。以下为手证，不作优先权主张。

## 1　任意维数上的结论

取光滑连通复射影 $X$，$\dim X=n$，$0\le p\le n$，$q=n-p$。给任意光滑复射影 $Y$，纯维 $2q$，带一个代数对合 $\tau$，并给一个态射 $f:Y\to X$。不要求它支配或有限。对 $\alpha\in H^{2q}(X,\mathbb F_2)$ 令
$$
          d_{Y,f,\tau}(\alpha)=\int_Y f^*\alpha\ \tau^*f^*\alpha.
$$
这是一个线性泛函，因为两个交叉项相同。它在模二 Poincaré 配对下对应的类，**总有一个整系数代数循环提升**。可以只用固定分量、其切丛和在 $Y$ 中的法丛构造。

具体写 $F$ 为 $Y^\tau$ 的一个连通分量，$a=\dim F$，$N_F$ 为法丛。令 $\Psi$ 在每个形式 Chern 根上作替换
$$
              x\longmapsto x+x^2+x^4+x^8+\cdots .
$$
按所需次数截断，因此下面是对称整多项式，分母在常数项一处展开。定义
$$
 Z_{Y,f,\tau}
 =\sum_{F:\,a\ge q}
  (f|_F)_*\left(
  \left[\Psi\!\left(\frac{c(T_F)}{c(N_F)}\right)\right]_{a-q}
           \cap[F]\right)\in{\rm CH}^p(X).                         \tag{1}
$$
中括号挑复余维。则
$$
       \boxed{\quad\int_X \alpha\, [Z_{Y,f,\tau}]
                           =d_{Y,f,\tau}(\alpha)\pmod 2 .\quad}     \tag{2}
$$
特别地，若所有固定分量的复维数至多 $q$，只需取恰好 $q$ 维的固定分量推前之和。若没有这等分量，所有读数必偶。

## 2　定位和总平方

以 $G=C_2$、$u\in H^1(BG,\mathbb F_2)$ 为生成元。$G$ 在 $X^2$ 上交换两槽。取 Steenrod 的等变外平方 $\mathscr P(\alpha)\in H_G^{4q}(X^2,\mathbb F_2)$，忘掉等变结构是 $\alpha\boxtimes\alpha$，在对角线上的限制按定义为
$$
              \sum_{i=0}^{2q}u^{2q-i}\operatorname{Sq}^i(\alpha).
$$
这里用的是普通拓扑运算，不要求 $\alpha$ 为代数类。见 [Steenrod–Epstein 的幂运算构造](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/steenrod-epstein.pdf#page=114)。沿等变态射 $(f,f\tau)$ 拉回并对 $Y$ 积分，所得等变类次数零，故其值正是 $d_{Y,f,\tau}(\alpha)$。

固定分量光滑，法丛上对合作用为负恒等，等变 Euler 类为 $\sum_j u^{2(2q-a-j)}c_j(N_F)$。逆掉 $u$ 后对固定分量作定位，再取 $u=1$，得到
$$
       d_{Y,f,\tau}(\alpha)
          =\sum_F\int_F \operatorname{Sq}\big((f|_F)^*\alpha\big)
                                    c(N_F)^{-1}.                    \tag{3}
$$
此处右边只取实顶次。定位可直接从等变 Thom 同构看出。在固定部补集上作用自由，Borel 上同调等于有限维商空间的上同调，正次数 $u$ 的高幂为零。于是逆掉 $u$ 后，每个类都来自固定部 Gysin 推前。限制再推前的自交因子就是法丛等变 Euler 类，其反元素存在，因为首项是 $u$ 的幂，其余系数在正次幂零理想内。参看 [Borel–Quillen 定位定理](https://web.math.ku.dk/~jg/grpactions.lectures.pdf#page=5)及 [Haution 对固定部的代数循环，命题 4.2.1](https://arxiv.org/pdf/1403.3604#page=17)。

总平方在有限维上同调环中是恒等加严格升次项，因 Cartan 公式是环自同构。对任意 $\beta$ 和 $b$，由 Wu 公式
$$
 \int_F \operatorname{Sq}(\beta)b
   =\int_F \operatorname{Sq}\bigl(\beta\operatorname{Sq}^{-1}b\bigr)
   =\int_F\beta\,\operatorname{Sq}^{-1}\bigl(c(T_F)b\bigr).
$$
用到复切丛的总 Stiefel–Whitney 类为总 Chern 类模二，以及 $\operatorname{Sq}(v)=w$。也可用嵌入欧氏空间的稳定法丛和 Thom 恒等式推导，见 [Milnor–Stasheff，第 11 章](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/milnstas.pdf)。在整 Chern 根上总平方给 $x+x^2$，其形式复合逆模二恰为 $\Psi$。对 $b=c(N_F)^{-1}$，分裂原理给 (1)、(2)。这个幂级数只用来指定一份整数提升，不主张不同整提升在整 Chow 群中相同。

## 3　允许实际交换不变的奇异循环

给 $X^2$ 上维数 $2q$、系数为整数的交换不变循环 $\Gamma$。要求循环本身不变。成对交换的两个不同分量在
$$
                     \int_\Gamma\alpha\boxtimes\alpha
$$
中的总贡献为偶。对逐个保持的不可约分量可取特征零等变射影解消，$f$ 取第一投影，第二投影正是 $f\tau$，得到适用 (2) 的模型。也可直接以一族给定光滑模型的推前作为输入，从而完全不用等变解消。按奇重数加总 (1)，得到整代数循环 $Z_\Gamma$，对所有 $\alpha$ 具有同一读数。

若只知道有理等价类、同调类或数值类在交换下不变，不能把它和交换像相加后除二再使用本页。相加会把本页检测的信息全抹掉。允许奇分母的实际循环，因为可以先乘以奇数清分母。

## 4　无需预先输入数值基的秩下界

给一批这样的维数 $2(n-p)$ 的对称循环 $\Gamma_i$，以及另一批维数 $2p$ 的对称循环 $\Lambda_j$。用 (2) 及模二 Poincaré 对偶求出两批线性泛函的代表 $z_i\in H^{2p}(X,\mathbb F_2)$、$w_j\in H^{2(n-p)}(X,\mathbb F_2)$。于是
$$
                b_p(X)\ \ge\
               \operatorname{rank}_{\mathbb F_2}
                    \left(\int_X z_i w_j\right).                  \tag{4}
$$
因为所得矩阵是两批真实整数代数循环交数矩阵模二，任一非零模二子式给非零整数子式。也可把任何已知的整数循环直接追加为行和列。若一边只用有理霍奇格作测试，直接给下界的是有理代数上同调像的维数。除非互补方向的数值配对另已控制，不能将这一版本也称为 (4)。

若 $n=2p$ 且 $\xi$ 是待检出的中次整霍奇类，某一对称对应给 $\int_\Gamma \xi\boxtimes\xi$ 奇数，则 (1) 直接给 $\int_X\xi[Z_\Gamma]\ne0$。若 $\xi$ 先消去此前全部已知代数类，这个 $Z_\Gamma$ 必给新方向。若 $\xi$ 自身与一切代数类正交，则对**全部**实际交换不变的整对应，这个二次读数都必须为偶。后一结论对任何整上同调类成立，不需要先假设其为霍奇类。
