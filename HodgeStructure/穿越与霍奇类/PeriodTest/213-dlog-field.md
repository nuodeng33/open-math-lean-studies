# 一枚底域微分的完整整像，两次取值足以辨认有理代数类

接主册第 1408 份。这里先将其一次参数微分结论移到域上。结论适用于 $k=\overline{\mathbb Q}$ 上的模型，也适用于**任意**光滑复射影簇，只需先固定一份较小的代数闭定义域。两次检验只在目标允许任意复系数时需要。

设 $L\subset\mathbb C$ 为代数闭子域，$X_0/L$ 光滑连通射影，$X=X_0\otimes_L\mathbb C$。置
$$
   W_L=\bigoplus_p H^p(X_0,\Omega^p_{X_0/L}),\quad
   \Gamma=\operatorname{ch}_{HH,L}K_0(X_0)\subset W_L,\quad
   A=\operatorname{span}_{\mathbb Q}\Gamma .
$$
普通霍奇类的比较中一律采用陈特征使用的 Tate 归一化。$A$ 等于各余维有理代数类的直和。对任一域 $F/L$，以 $X_F=X_0\times_L F$ 记换底，定义
$$
     \mathcal J_F: K_1(X_F)
      \longrightarrow HH_1(X_F/L)
      \longrightarrow \Omega^1_{F/L}\otimes_L W_L                     \tag{1}
$$
为陈特征后在绝对微分中恰取一枚底域微分，规定它在前时为正。此处的“绝对”指相对于 $L$，在 $L=\overline{\mathbb Q}$ 时也是相对于 $\mathbb Q$。对一般 $L$，(1) 可由 $\mathbb Q$ 底的陈特征先投到 $L$ 底而得。投影的直接和分解来自给定的常族模型
$$
        \Omega^1_{X_F/L}
           =(\Omega^1_{X_0/L})_F\oplus
                    (\mathcal O_{X_F}\otimes_F\Omega^1_{F/L}).
$$
所以 (1) 的对象与张量结构并未假设原复簇能降到代数数域。

## 一　自然的整像

采用第 1408 份的整数 $c_X$。对任一特征零扩域 $F/L$，有
$$
 d\log(F^\times)\,\Gamma\ \subseteq\ \operatorname{im}\mathcal J_F
           \ \subseteq\ c_X^{-1}d\log(F^\times)\,\Gamma .              \tag{2}
$$
这里按加法取生成群。若 $F$ 代数闭，则两端本来一致，且
$$
 \boxed{\quad
     \operatorname{im}\mathcal J_F
       \simeq (F^\times/L^\times)\otimes_{\mathbb Q} A ,
       \qquad [f]\otimes a\longmapsto d\log f\otimes a .
 \quad}                                                              \tag{3}
$$
这给出整 $K_1$ 的实际像，没有对输入群作有理化。

先核对常族上的整零次陈特征保持 $\Gamma$。任一 $K_0(X_F)$ 类可下降到有限生成域，再铺到 $X_0\times_L S$，其中 $S$ 在 $L$ 上光滑整、仿射。可用两个向量丛之差，延拓有限份转移矩阵并缩底。整类的 de Rham 陈特征在全部纤维是同一向量，因 Künneth 投到 $S$ 次数零只剩 $H^0_{\rm dR}(S/L)=L$；正次在相对纤维微分上消失。取光滑射影纤维的霍奇分次，得到同一份普通陈特征。比较泛点与任一 $L$ 点即知 $\operatorname{ch}_{HH,F}K_0(X_F)=\Gamma$。特别，$X$ 的普通整格恰为这里的 $\Gamma$。它的有理基在复数上仍线性无关，由各个余维的贝蒂有理性与纯霍奇型可知。

(2) 左端取 $[f]\cdot x$，$x\in K_0(X_0)$。右端取任一 $\alpha\in K_1(X_F)$，下降并铺为 $K_1(X_0\times S)$ 的元素。这一步可在正则情形用向量丛的正合范畴。每份代表环路只用有限张图、有限个对象、正合列与相容关系，均可下降及缩底。也可直接用代数 $K$ 理论对带仿射过渡映射的滤过极限连续。

对 $X_0\times S$ 在 $L$ 上读 $W_L\otimes_L H^0(S,\Omega^1_{S/L})$。扩到 $\mathbb C$ 后正好是 1408 的 $J_{S_\mathbb C}$。该页证明乘 $c_X$ 后可由若干 $\gamma\in\Gamma$ 与 $g\in\mathcal O(S_\mathbb C)^\times$ 的对数微分给出。在这里每个 $g$ 除去一枚复常数后都来自 $\mathcal O(S)^\times$。确实，取 $S$ 的光滑射影补齐，在边界上每个素除子都几何整，故 $g$ 的除子从 $L$ 上拉来。该除子线丛在扩域后平凡，因整体截面与域扩张交换，对它及其逆都取非零截面可知在原域已平凡。两个同除子的函数相差常数。这份常数在所用**复数底**的微分下为零。于是得到定义在 $L$ 上的等式，先由忠实扩标量取回，再沿泛点拉到 $F$ 取 (1) 即得右端。未将一个只在复数底取微分后成立的常数等式直接沿超越点求导。

$F$ 代数闭时，$F^\times/L^\times$ 唯一可除，$d\log$ 在该商上单射。所有有限分母均可吸收到 $f$ 的根里。(3) 的单射由 $A$ 的有理基在 $L$ 上仍独立即得。

还有一个适用于投影像的加强。若 $f_1,\ldots,f_b$ 在 $F^\times/L^\times$ 中有理独立，则各 $d\log f_i$ 在 $\Omega^1_{F/L}$ 中对 **$L$ 系数**独立。先降到生成这组函数的有限生成扩域，因特征零，其微分张到 $F$ 后仍单射。取光滑射影模型，主除子的系数矩阵在有理数上列满秩，否则有非平凡整乘积为常数。在各素除子上取留数就给出同一个矩阵，故在 $L$ 系数下仍独立。于是把 $W_L$ 再沿任一 $L$ 线性映射投去，用 $A$ 的有理像替换 (3) 中的 $A$，所得张量映射仍为单射，即使投影后有理基对 $L$ 已不独立。

## 二　任意复方向与贝蒂有理方向

下取 $F=\mathbb C$，记 $\Omega=\Omega^1_{\mathbb C/L}$。预选 $t_1,t_2$ 对 $L$ 代数独立。设 $P:W_L\to U_L$ 是任一 $L$ 线性映射，写 $\mathcal J^P=(1\otimes P)\mathcal J_{\mathbb C}$，$b\in U_L\otimes_L\mathbb C$。则
$$
        b\in P(A)\quad\Longleftrightarrow\quad
         d\log t_i\otimes_{\mathbb C} b\in\operatorname{im}\mathcal J^P
                                    \quad(i=1,2).                     \tag{4}
$$
右侧用自然识别 $\Omega\otimes_{\mathbb C}(U_L\otimes_L\mathbb C)=\Omega\otimes_L U_L$。正向用 (3)。反向取 $U_L$ 的一组基。由两次检验，各坐标 $b_j$ 都使 $b_j\,d\log t_i$ 是闭的一形式。因此 $db_j$ 同时与两个独立的一形式外积为零，只能为零。故 $b_j\in L$。现在从第一次检验取一份表达
$$
                 d\log t_1\otimes b=\sum_\nu d\log g_\nu\otimes a_\nu,
                         \quad a_\nu\in P(A).
$$
在所有函数的共同光滑射影模型上取 $t_1$ 有零或极的任一素除子，给出整系数的赋值等式，除以 $t_1$ 的非零赋值即得 $b\in P(A)$。所以若事先已知 $b\in U_L$，一次测试便够。若允许任意复系数，一次通常不够，例如 $X_0$ 是点时，$b=t_1/(t_1-1)$ 由 $d\log(t_1-1)$ 通过第一次检验，却不在 $\mathbb Q$。

若 $P$ 为恒等，$b$ 是给定的贝蒂有理霍奇类放在一个余维，仍只需第一次检验，**不要求** $b$ 的 de Rham 坐标已属于 $L$。确实检验已迫 $b\in\operatorname{span}_{\mathbb C}A$，取回贝蒂有理子空间即有结论。对任意给定的复簇总能选有限生成定义域在复数中的代数闭包作 $L$，所以这些结论不局限于代数数模型。

## 三　完整绝对负循环的版本

令 $k=\overline{\mathbb Q}$。对上段贝蒂有理的 $b$，(4) 的左侧还等价于存在一份 $\widehat b\in HN_0(X/k)$，使其复数底 Hochschild 边缘为 $b$，且
$$
                \operatorname{ch}^-([t_1])\,\widehat b
                  \in \operatorname{ch}^-\big(K_1(X)\big)
                       \quad\text{于 }HN_1(X/k).                      \tag{5}
$$
若 $Nb=\operatorname{ch}_{HH,\mathbb C}(x)$，取 $\widehat b=\operatorname{ch}^-(x)/N$，(5) 由 $[t_1^{1/N}]\cdot x$ 实现。反向先到 $L$ 底，再读恰一枚底域微分。单位贡献 $d\log t_1$，所以其余成分只能取 $\widehat b$ 的无底微分投影，即得到 (4) 的第一次检验。对一般复方向同样取 (5) 的两次测试即可，且正向可共用一枚 $\widehat b$。

本页只确定实际一次类在这份投影中的像和上述乘积条件。任意给定 $\widehat b$ 的高次分量不保证满足 (5)，主册 1398 的一枚尖点取值也仍须处理被扣掉的整格。下一页把多份输入共用一次扩域的真正次数算出。
