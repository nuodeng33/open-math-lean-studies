# 辅助观测可以任意非线性，若见证点的取值仍有独立方向，就能同时消去全部自适应代数支撑

设 $X$ 光滑连通复射影，$\dim X=2n$。取 $1\le r\le n$，给出 $r$ 份线丛 $L_i$ 及有限维复截面空间 $A_i\subset H^0(X,L_i)$ 无基点。用
$$
 A=\prod_{i=1}^r A_i^2,\qquad S=(\mathbb P^1)^r,\qquad
                 F_{i,a,s}=s_{i0} a_{i0}+s_{i1} a_{i1}.
$$
一个参数 $a\in A$ 指定全部铅笔。设 $\alpha\in H^{2n}(X,\mathbb Q)$ 满足
$c_1(L_i)\alpha=0$ 对每个 $i$ 成立。

## 1　定理，含非线性条件和例外集

指定光滑射影 $B$ 及 $\sigma:B\to S$，向量丛 $G\to B$ 与向量丛满射
$$
                     \rho:A\otimes\mathcal O_B\longrightarrow G .
$$
允许另给任一射影态射 $\kappa:P\to\operatorname{Tot}(G)$，$P$ 光滑不可约、未必适当。例如任一闭子簇先取解消。记 $p\mapsto b$ 为复合到底的映射，$s=\sigma(b)$。定义
$$
 \mathscr B=\{(a,p):\rho_b(a)=\kappa(p)\},\qquad
                  \delta=\dim P-\operatorname{rank}G .
$$
假定 $0\le\delta<r$，且 $\mathscr B$ 支配 $A$。若不支配，所述见证对一般参数为空。定义
$$
 \mathscr I=\{(a,p,x):(a,p)\in\mathscr B,\ x\in X,\
                       F_{i,a,s}(x)=0\quad(1\le i\le r)\}.
$$
在 $X\times P$ 上，称以下映射不满的点为例外集 $R$：
$$
 A\longrightarrow G_b\oplus\bigoplus_i (L_i)_x\otimes\mathcal O_i(1)_s,\qquad
     a'\longmapsto(\rho_b(a'),(F_{i,a',s}(x))_i).
$$
只要求对一般 $a$ 有 $\dim(\mathscr I_a\cap R)<n$，不要求 $R$ 为空。

**手证。** 对很一般的 $a$，凡不可约 $n$ 维子簇 $Z\subset X$ 落在 $\mathscr I_a\to X$ 的像中，必有
$$
                             \int_Z\alpha=0 .
$$
这里 $Z$ 和点对点的辅助见证均可在看到 $a$ 后再选。该结论对任意 $\alpha$ 同时成立。允许预先指定任意可数多份辅助模型，各自满足上述假设。没有要求 $\deg L_i$ 趋于无穷。$\rho$ 必须事先给出，辅助条件本身则可非线性且有奇点。

## 2　证明

$\mathscr B\to P$ 是仿射丛，$\mathscr B\to A$ 是射影态射，因为它是 $\kappa$ 沿 $B\times A\to\operatorname{Tot}(G)$ 的换底再复合射影投影。由泛光滑性，对一般 $a$，$\mathscr B_a$ 光滑射影，维数 $\delta$。同理 $\mathscr I$ 去掉 $R$ 是 $X\times P$ 去掉 $R$ 上的仿射丛，因方程组在余下的向量空间内可解。每个一般纤维 $\mathscr I_a$ 去掉 $R$ 是光滑的或空，非空时维数
$2n+\delta-r\ge n$。它在 $X\times\mathscr B_a$ 中由 $r$ 道方程给出，故只要非空，每个分量维数至少 $2n+\delta-r$。例外维数条件排除全部只落在 $R$ 内的分量。这说明整个纤维是预期维数的正则零集，例外部分不影响基本类。

若有见证，先用射影性和泛有限多截面，将 $Z$ 提成 $\mathscr I_a$ 上一枚 $n$ 维整循环，推回为 $Z$ 的正倍数。对全部可能循环用相对 Hilbert 概形的可数分层。很一般 $a$ 上若有非零读数，必有一份支配 $A$ 的连通标记层，仍在一般标记上有该非零读数。此处只用送往 $X$ 的同调类在连通的平坦循环族中不变。该层切一份有限 étale 多截面，在开部取循环迹，保留非零读数，再闭合到 $\mathscr I$。所得全局循环在 $\mathscr I$ 去掉 $R$ 上余维
$c=n+\delta-r$。由仿射丛的 Chow 同伦不变性及开集定位，它在去掉 $R$ 上来自 $X\times P$ 的一份余维 $c$ 循环类。

取一般 $a$，用光滑开部上的限制或对参数点的精细 Gysin。所得循环类在 $\mathscr I_a$ 去掉 $R$ 上等于某一份
$\gamma\in H^{2c}(X\times\mathscr B_a,\mathbb Q)$ 与其基本类的 cap。确实，只需把得到的 $X\times P$ 系数类沿 $X\times\mathscr B_a\to X\times P$ 拉回。由 Borel–Moore 定位，差来自 $H_{2n}(\mathscr I_a\cap R)$，该群为零。故在 $X\times\mathscr B_a$ 上推前等于
$$
              \gamma\prod_{i=1}^r\big(c_1(L_i)+\eta_i\big),
                        \qquad \eta_i=\sigma^*c_1(\mathcal O_i(1)).
$$
$\prod_i\eta_i=0$，因为 $\dim\mathscr B_a=\delta<r$。其它每项含某个 $c_1(L_i)$，故与 $\alpha$ 配对全零，矛盾。

## 3　消去任意数量铅笔的整张奇异参数部

令所有 $A_i$ 能在每个 $y\in X$ 同时指定一阶射流，且在另一枚 $x\ne y$ 额外指定函数值。取
$$
 B=\mathbb P\big((\bigoplus_i L_i\boxtimes\mathcal O_i(1))^\vee\big)
                          \longrightarrow X_y\times S ,
$$
射影丛参数为余切系数直线 $[\lambda]$。在 $B$ 上取 $G$ 为沿 $X_y$ 的一阶射流丛的商，保留全部函数值以及 $\lambda$ 收缩后的梯度。严格地，模去零值射流中被 $\lambda$ 消掉的导数，故无须选择联络。其秩为 $r+2n$。取 $P=B$ 及 $\kappa$ 为零截面，$\delta=r-1$。此时 $\mathscr B_a$ 参数化全部
$$
        (y,s,[\lambda]),\qquad F_{i,a,s}(y)=0,\qquad
                                   \sum_i\lambda_i d_yF_{i,a,s}=0 .
$$
若有这样的点，则 $X_{a,s}$ 是不横截的完全交，或至少发生维数超额。例外集只可能在 $x=y$，故在纤维里维数至多 $r-1<n$。定理说明

**即使先看完所有铅笔，再在整张奇异参数关联的任意部分上挑选 $n$ 维代数支撑，也永远不能检出原簇中被各 $c_1(L_i)$ 消去的类。**

此处 $r$ 可到 $n$。没有使用单节点假设、消失球独立、弱 Lefschetz 或 Nori 连通性。对只讨论代数支撑的第 61 页，在 $D$ 泛落入奇异参数部时可直接用本节替代节点论证。光滑一般参数中的任意自适应真子簇 $D$ 未必有定理的低秩辅助观测，不能同样删去。

## 4　更粗的取值条件

同一结论可以保留少量不分离的点。若对每一 $y$，使某一 $A_i$ 在 $y$ 的射流和 $x$ 的值不能独立的 $x$ 构成维数至多 $u$ 的集合，只需 $r+u\le n$，因为 $\dim(\mathscr I_a\cap R)\le r-1+u$。还可以直接估计该集合与 $F_{i,a,s}(x)=0$ 的交。若一阶射流本身不满，须先把取值和梯度改成相应秩分层上的像丛，不能直接沿用 $r+2n$ 这个秩。
