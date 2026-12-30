# 希尔伯特平方的整商只有一个标量，反辛对合消掉最后的二

沿[第四份](./04-graph.md)，但起初不假设反辛自同构存在。令 $S$ 为复射影 K3，$X=S^{[2]}$，$T_S$ 的自伴有理霍奇自同态全为标量。取任意 $\alpha=[\mu(B)]\in\operatorname{Br}(X)$，写 $\beta=[B]\in\operatorname{Br}(S)$。沿该份第三节的吹起图记
$$
       S^2\xleftarrow{\rho}\widetilde Z\xrightarrow q X,\qquad
       E\xrightarrow{j}\widetilde Z,\qquad
       E\xrightarrow{\pi}S,\qquad
                    \Theta=\rho_! q^\ast .
$$
在 X 上记整霍奇 K 群为 $T_\alpha$，其中的代数同扭虚类像为 $A_\alpha$。对 $x\in T_\alpha$，定义 $\lambda(x)$ 为 $\Theta x$ 在[第四份第一、二节](./04-graph.md)超越格 U 上的标量。因 $\Theta x$ 交换对称，标量存在且为整数。

**结论。** 对所有这些扭曲，包括二幂扭曲，均有
$$
        \lambda(T_\alpha)=\mathbb Z,\qquad
        T_\alpha/A_\alpha\simeq\mathbb Z/\lambda(A_\alpha),\qquad
        \operatorname{ord}(2\beta)\mathbb Z\subseteq\lambda(A_\alpha).
                                                                    \tag{1}
$$
特别地，周期一或二时整满射。若 S 有反辛自同构，商群的阶还整除二。若 S 有反辛**对合**，则对全部扭曲整满射。本篇不通过把有理类除以二证明整性，二进指数将在第二节逐项算出。

## 一　两种整格

用第四份所选的相容拓扑解扭。对这里的拓扑 K 计算，可以使用普通群。下文 M 表示 $K^0_{\rm top}(S)$，讨论霍奇性时带回扭曲。令
$$
             j_-(b)=j_!\big(\mathcal O_E(-1)\,\pi^\ast b\big).
$$
由第四份末节的 Thom、自交和射影丛论证，吹起上的交换不变部分为
$$
             W=\rho^\ast(M\otimes M)^{\mathfrak S_2}\ \oplus\ j_-(M).
                                                                    \tag{2}
$$
这里右边第二份 M 的扭曲是 $2\beta$。两份投影依次是 $\rho_!$ 和 $-\pi_!j^\ast$ 作用于去掉第一项后的余量。

先证明
$$
 \rho_! q^\ast K^0_{\rm top}(X)=(M\otimes M)^{\mathfrak S_2},\qquad
            j_-(\psi^2 M)\subset q^\ast K^0_{\rm top}(X).            \tag{3}
$$
M 由拓扑线丛的类加法生成，因为一陈能取遍 $H^2(S,\mathbb Z)$，两条一陈交数一的线丛 $L_1,L_2$ 使 $(L_1-1)(L_2-1)$ 的点坐标为一。

任取 S 上拓扑线丛 L。X 上取一陈 $\mu(c_1(L))$ 的拓扑线丛，其拉回就是 $\rho^\ast(L\boxtimes L)$。再张一陈为半例外除子的线丛，它的拉回为 $\mathcal O_{\widetilde Z}(E)$。两种拉回之差为 $j_-(L^2)$。这得到 (3) 第二条以及第一条中的每份 $L\otimes L$。还需要不同线丛的对称和。

对任意 $a\in M\otimes M$，以 $\tau$ 表示换位，$\Delta:S\to S^2$ 为对角。则
$$
 q^\ast q_!\big(\rho^\ast a\otimes\mathcal O(E)\big)
                 =\rho^\ast(a+\tau a)+j_-(\Delta^\ast a).           \tag{4}
$$
确实，$q^\ast q_!$ 的核由 $\widetilde Z\times_X\widetilde Z$ 的结构层给出，因 q 平坦，导出纤维积没有高 Tor。这份纤维积是对角与换位图的并，两者沿 E 相交。可在局部方程 $u^2=v^2$ 上直接检验。把结构层限制到对角，核为换位图上的 $\mathcal O(-E)$。该代数核的 K 类等式也在拓扑 K 中成立，作用到任意拓扑输入即得 (4)。也可交换这两张图来取正合列。

用 (4) 得到 (3) 的对称和，因 $j_-$ 项在 $\rho_!$ 下为零。这些和与线丛的对角平方一起，按顶点逐项展开就张满不变整格。

## 二　为何整核恰为二次 Adams 的像

用拓扑 Euler 配对 $(u,v)=\chi(u^\vee v)$。光滑紧复流形上整拓扑 K 无挠时，该配对幺模，由 K 理论的 Poincaré 对偶和泛系数公式即得。这里 S 与 X 的无挠性也可用它们无奇次且无挠的整上同调和 Atiyah–Hirzebruch 谱序列。以下判别式都取绝对值。

在 (2) 的分解下，Euler 配对矩阵是三角块形，因为 $\rho_!j_-=0$。第一块为 M 的 Euler 配对的张量平方限制到不变格。第二块为 M 的原配对。后一点由
$$
             j^\ast j_-(b)=(\mathcal O_E(-1)-1)\pi^\ast b
$$
及 $\pi_!\mathcal O_E(-1)=0$ 得到，把第一输入先拉回再对偶即可。这里不要求吹起本身有平凡典范丛。

M 的秩为 24。第一块判别式为 $2^{\binom{24}2}=2^{276}$。例如在普通基与其 Euler 对偶基上分别取对角平方与不同轴的对称和，这两份都是不变格的整基。所得交矩阵对角平方处为一，对称和处为二。因此 W 的秩为 $300+24=324$，判别式为 $2^{276}$。

另一方面 $K^0_{\rm top}(X)$ 秩为 324，由希尔伯特平方的偶 Betti 数 $1,23,276,23,1$。$q^\ast$ 单射，因为 $q_!q^\ast=1+D$，D 是反号线丛，故该算子在有理数上可逆。在拉回的 Euler 矩阵中，等价于给 X 上第二输入乘 $1+D$。其行列式为 $2^{324}$，因为 $D-1$ 幂零。故
$$
                 [W:q^\ast K^0_{\rm top}(X)]
                       =2^{(324-276)/2}=2^{24}.
$$
由于 (3) 第一条，这个指数已经全部出现在第二块。又 $\psi^2$ 在 M 的有理陈特征上取特征值 $1,2,4$，重数分别为 $1,22,1$，指数恰为 $2^{24}$。结合 (3) 第二条可知
$$
                  q^\ast K^0_{\rm top}(X)\cap j_-(M)
                              =j_-(\psi^2 M).                        \tag{5}
$$

## 三　代数输入也有两种升法

对 S 上一份 $\beta$ 扭曲向量丛 V，取
$$
                    F=\rho^\ast(V\boxtimes V)\otimes\mathcal O(E)
$$
为 $\widetilde Z$ 上的 $q^\ast\alpha$ 扭曲丛。它可以对换位线性化，并使 E 上的作用按总号就是两份 V 的交换。说明如下。

先在 S 侧取第四份第三节的有限 gerbe，乘积上用两份扭曲的和。外积有自然交换作用。第四份选定的带状等价与它在换位下的变换只差一份 $\mu_n$ 挠子。因 $H^1(\widetilde Z,\mathbb Z/n)=0$，这种挠子都平凡，可以选一份等价之间的同构。所得 F 的换位提升的平方至多是一份常标量，因为在 gerbe 等价上的两次选择之差是全局 $\mu_n$ 截面。将提升乘一个复数即可调成真正的群作用。在固定除子 E 上作用与两因子交换只差一个常标量，该标量平方为一。这里的符号也吸收了 $\mathcal O(E)$ 的天然作用。故两特征丛就是对称平方与外平方，从 S 拉回再张 $\mathcal O_E(-1)$，顺序可互换。在 E 上识别拉回扭曲与 $2\beta$ 时沿用上述有限等价，拓扑根不差非平凡线丛。

在 $q_*F$ 中取正、反号部分 $G_+,G_-$，均为 X 上的同扭代数丛。有正合列
$$
            0\to q^\ast G_\pm\to F\to j_* (F|_E)_{\mp}\to0 .
$$
局部在固定点取换位特征基的提升，再平均到对应特征空间；由 Nakayama 引理它们仍为局部基。每个基元上的求值映射为恒等或乘一枚例外方向的局部方程，故得所列余核。对扭曲丛可先在底上局部平凡化再核对。

因此
$$
              \Theta G_+=\Theta G_-=V\otimes V,\qquad
                   q^\ast(G_+-G_-)=\pm j_-(\psi^2 V).              \tag{6}
$$
第一式用 $\rho_!\mathcal O(E)=1$ 和 $\rho_!j_-=0$，第二式用 $\operatorname{Sym}^2 V-\bigwedge^2 V=\psi^2 V$。此外 (4) 用代数输入时也给代数构造，可得所有外积的对称和。若输入为代数虚类，可以在带有限根的光滑 gerbe 上用同权局部自由层的有限消解。对角平方以加法展开，二次 Adams 为加法映射。因此 (6) 所需的两项实现对任意代数虚类仍成立，无须对虚类直接选特征丛。

## 四　标量为零时的整实现

若 $x\in T_\alpha$ 且 $\lambda(x)=0$，按第四份第二节，$\Theta x$ 在 P 的对称张量整格中。P 的整基可由 S 上同扭代数虚类实现。由 (4)、(6) 减掉一份 $A_\alpha$ 中的类后，可设 $\Theta x=0$。

由 (5) 可写 $q^\ast x=j_-(\psi^2 u)$，其中 $u\in M$ 整。第四份末节给出 $\psi^2 u=-\pi_! j^\ast q^\ast x$ 为 $2\beta$ 下霍奇类。因此 u 是 $\beta$ 下霍奇类。确实，$e^{-2B}\operatorname{ch}(\psi^2 u)$ 的各项分别为 $e^{-B}\operatorname{ch}(u)$ 相应项的 $1,2,4$ 倍。故 u 有代数代表，用 (6) 的差实现，并用 $q^\ast$ 的整单射回到 X。这样证得 $\ker\lambda\subseteq A_\alpha$。

## 五　标量一在拓扑上总存在

取 M 的 Mukai 配对逆张量 $K$。它是交换对称的整霍奇张量，在 U 上给恒等。因 Mukai 格偶且幺模，其逆矩阵的对角也全偶，故可取一份**整**张量 a 使 $a+\tau a=K$。这里不需要 a 自身是霍奇类。

用式 (4) 取拓扑 $x=q_!(\rho^\ast a\otimes\mathcal O(E))$，得
$$
                q^\ast x=\rho^\ast K+j_-(\Delta^\ast a).
$$
其中 $2\Delta^\ast a=\Delta^\ast K$，故 $\Delta^\ast a$ 已经是 $2\beta$ 下的整霍奇类。于是 $q^\ast x$ 为霍奇类，进而 x 为霍奇类，因为 $q_!q^\ast=1+D$ 的有理逆保持霍奇型。又 $\Theta x=K$，所以 $\lambda(x)=1$。这证明式 (1) 的前两项。

## 六　哪些图可以给出生成元

写 $i=qj:E\hookrightarrow X$。令 $t=\operatorname{ord}(2\beta)$。取 S 上 $2\beta$ 扭曲的秩 t 代数虚类 a。存在性也可由第四份第一节得到，因为 $2tB$ 与一枚整类之差在有理除子格中，故存在秩 t 的整霍奇 K 类。取
$$
                   x=i_!\big(\mathcal O_E(-1)\pi^\ast a\big) .
$$
沿 q 平坦拉回出现厚度二的 E，按一次理想过滤，得到
$$
            q^\ast x=j_!\big((\mathcal O_E(-1)+1)\pi^\ast a\big).
$$
所以 $\Theta x=\Delta_!a$，超越标量为 t。证得式 (1) 的末项。

若 S 有反辛自同构，第四份的代数图类可代入式 (4)，给 $-2$ 这个标量。若该自同构 f 为对合，改取
$$
                  W=\overline{\{\{z,f(z)\}:z\ne f(z)\}}
                                 \ \subset X .
$$
它是不可约曲面，且其解消上的全纯二式拉回为零，因为再拉到 S 上的有序对参数得到 $\sigma_S+f^\ast\sigma_S$。因此解消上的 $\alpha$ 扭曲为零。确实，解消到 X 的拉回杀掉整个有理超越格，故把 $\mu(B)$ 送入有理除子格。在解消上取同扭线丛推前，即得 $x\in A_\alpha$，起始余维二项为 $[W]$。

在非对角开集上 $q^\ast[W]$ 的有序原像恰为一份 f 的图，重数一。这一步用到 $f^2=1$。有限平坦拉回不产生仅在边界上的新二维分支。因此 $\rho_*q^\ast[W]=[\Gamma_f]$。按第四份的图计算，$\lambda(x)=-1$。结合式 (1) 得全部扭曲下的整满射。

这一步把任意同号扭曲的原题余核缩为一份整标量理想。任意反辛自同构只保证标量二，反辛对合给出单位；对没有此类自同构的曲面，式 (1) 仍为有效的整商公式。
