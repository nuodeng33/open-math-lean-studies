# 底上的平展字符可一起搬到总和，且不移动支撑

在 [301](./sum-jacobian-high.md) 取 $\pi:C\to B$ 为有限 Galois 盖，群 $G$，最大平展阿贝尔中间盖 $e:B_0\to B$，群 $\Gamma$；不是指最大任意平展盖。令 $A=J_B$，$p:A'\to A$ 是与 $\Lambda=\pi_*H_1(C,\mathbf Z)$ 对应的同源，核为 $\Gamma$。于是 $B_0=B\times_A A'$，取定 $C\to B_0$ 后有提升 $\tilde f:C\to A'$，满足
$$
            p\tilde f=f,\qquad \tilde f(gx)=\tilde f(x)+\bar g ,
$$
其中 $f:C\to A$，$\bar g\in\Gamma$ 为 $g$ 的商像。

## 一　相对对应的扭曲函子

对 $\ell:\Gamma\to\mathbf C^\times$ 定义 $\Theta_\ell$。一张 $X\to A$ 先换为 $\tilde X=X\times_A A'$，仍以 $A$ 为标记底，再按换层取 $\ell$ 部分，平移不变。对应在
$$
          (X\times_A Y)\times_A A'\ \hookrightarrow\
                         \tilde X\times_A\tilde Y
$$
上作平展拉回再推前，即两端用**同一份**提升，最后取 $\ell$ 角。该对应与换层交换。沿中间位置复合时，一旦中间提升相同，全部三端已用同一提升，精细交与平转换底相容，故保持复合。单位图亦保持。因此给出幂等分裂范畴上的加性函子。它显然保留一点支撑的位置。

对若干份取积，提升相加给
$$
 \prod_j\tilde X_j\longrightarrow
                       \left(\prod_j X_j\right)\times_A A' .
$$
这是由 $\ker(\sum:\Gamma^k\to\Gamma)$ 作商的有限平展盖。由图与按次数归一的转置图，其不变部分正是右侧。各槽 $\ell$ 的乘积角色从和下降为 $\ell$，故有实际同构
$$
                  \mathop{\star}_j\Theta_\ell(P_j)
                          \simeq \Theta_\ell(\mathop{\star}_j P_j)
\tag{1}
$$
对所有直和项成立。相容性可在每个对应的支撑上看，指定一个输入端的总提升及其逐份分解时，输出端用一模一样的逐份提升，恰给该有限平展图的换底。推前和交的相容性正给 (1) 对应的自然性。所有重排与加法交换，故也保留通常对称幂。单位点上是有限集的一个字符部分，即单位点。

## 二　子群上的角色若从底延来

任取 $H\le G$，记 $D=C/H$。设 $\chi=\ell|_H$，即限制前先经 $G\to\Gamma$。在 [301](./sum-jacobian-high.md) 的 $M$ 中有
$$
     \operatorname{Hom}_H(\chi,M)
              \simeq \Theta_\ell\big(\operatorname{Hom}_H(\mathbf1,M)\big).
\tag{2}
$$
核对方向。按 $\tilde f$ 识别 $\tilde C=C\times\Gamma$，用坐标 $\gamma=a'-\tilde f(x)$。提升的 $g$ 图保持 $a'$，故在 $\gamma$ 上加 $-\bar g$。取换层 $\ell$ 部分后，该图为 $\ell(\bar g)^{-1}$ 乘原 $g$ 图。另一方面，$R$ 的每项都保 $\tilde f$，故仍为原 $R$。对 $H$ 的平凡平均施此操作得到相应 $\chi$ 幂等，约定群作用用图的正向。

将 $\bar H$ 写为 $H$ 在 $\Gamma$ 中的像。$D_0=B_0/\bar H$ 恰为 $D\to B$ 的最大平展阿贝尔中间层，因为任何这样的中间层都从 $C$ 给出，且须由 $H$ 固定。于是
$$
          \operatorname{Hom}_H(\mathbf1,M)\simeq M(D\to B).
\tag{3}
$$
左边先取 $H$ 不变得 $D$，被扣掉的 $B_0$ 项在取不变后是 $D_0$。从 $D_0$ 到 $D$ 的拉回与相应归一迹确为同一对箭头，因 $C\to B_0\to D_0$ 和 $C\to D\to D_0$ 是同一态射，按各自总次数归一即可。凡此均在相对 $A$ 上按有限图计算。

特别由 [303](./sum-jacobian-point.md)，(2) 左边的最高卷积对称幂是一份**点 Tate**。因为 (1) 保持对称幂，对任一固定点 Tate 做 $\Theta_\ell$ 只取有限组点的一个一维字符位置，并不改变 Tate 位移或点值。次数为 $2g(D)-2g(D_0)$，因为 (1) 给出高一次全消、临界次仍为点 Tate，结合 296 的最短消失阶即可。
