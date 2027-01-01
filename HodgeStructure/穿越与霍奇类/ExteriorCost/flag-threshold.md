# 不是单个七阶例子。每份一次读数的启动维数恰为六倍加一

工作手证。接 JetCriteria 的 rank-slope-XXXVII–XL。设 $n,\ell\ge2$，$J_\ell$ 为厚度 $\ell$ 的 $n$ 阶幂零锥喷射，$L(\tau)=A+\tau L_1+\cdots$，模 $\tau^\ell$。在 $A$ 正则幂零的开部写 $L_1=[D,A]$，$\mu_i=\operatorname{tr}(A^iD)$，$1\le i<n$。沿上述手证，$i\ell>n$ 时 $\mu_i$ 是半正规化上的正则函数，在每一枚点上由稳定格公式计算。

**结论。** 若 $\ell\ge n+1$，要求 $L_1=0$，则
$$
 \boxed{\quad
     \left\{(\mu_1,\ldots,\mu_{n-1})(L)\right\}
       = \mathbb C^{\lfloor(n-1)/6\rfloor}
                    \times 0^{\,n-1-\lfloor(n-1)/6\rfloor}.
       \quad}                                                     \tag{1}
$$
这是每条读数的一次联合像。**所有取值**都可以用真正幂零的有理矩阵弧同时取得；反向排除允许任意有限喷射，无须真弧提升。把 $\tau$ 换成 $s\tau$ 得普通一阶为零的曲线，上述值恰是各半正规化读数的 $s$ 导数。这里不对任意别的曲线作同一断言。

下面先解决与底无关的完整旗问题，再处理有限喷射的换格。核心输入是六次零不变子空间的已知分次定理。

## 1　不论分块大小，六级降旗都可以分次

设 $0=G_0\subseteq G_1\subseteq\cdots\subseteq G_6=V$ 是至多六步的旗，允许重复。若 $N G_j\subseteq G_{j-1}$，则有保持该旗的整数分次使 $N$ 齐次一次。特别有保持旗的 $H$ 满足 $[H,N]=N$。

这里用 [Ringel–Schmidmeier 第 2 节第 33 页](https://arxiv.org/pdf/2405.18592#page=33) 的结论，任意 $Z^6=0$ 的有限维空间及其中**一份**不变子空间 $\mathcal U$ 都可同时分次，使 $Z$ 为一次，$\mathcal U$ 为分次子空间。若取相反的箭头次序，将所有次数取负即可。参见其[原覆盖证明](https://arxiv.org/abs/math/0608666)。从一份不变子空间到多份旗不能直接反复套用，以下给出所需的转换。

对每层 $G_j$ 的一组基，各向量各取一份长 $j$ 的前移链。把所有链直和为 $P$，前移为 $Z$。定义 $\pi:P\to V$ 将链首送到对应基向量，后续按 $N$ 作用。由降旗，有 $\pi Z=N\pi$，且 $\pi$ 满射。对每个 $s$ 还有
$$
                       \pi(\ker Z^s)=G_s .
$$
左边含第 $s$ 组链首的像。短链的像全在 $G_s$，长 $j>s$ 的链仅最后 $s$ 槽被 $Z^s$ 杀掉，其像在 $N^{j-s}G_j\subseteq G_s$。

对 $(P,\ker\pi,Z)$ 应用上述定理。每个 $\ker Z^s$ 自动为分次子空间。故商分次给出所需结果。以次数为特征值作用就给 $H$。

## 2　把每 $i$ 步合成一步

给完整旗 $0=F_0\subset F_1\subset\cdots\subset F_n=V$，记保旗算子空间为 $\mathfrak b$，严格降旗者为 $\mathfrak u$。若 $A,[D,A]\in\mathfrak u$，则
$$
              A^i,\quad [D,A^i]=
                       \sum_{j=0}^{i-1} A^j[D,A]A^{i-1-j}
$$
均至少降 $i$ 步。当 $n\le6i$ 时，取 $G_s=F_{\min(si,n)}$。上一节给保持 $G$ 的 $H$ 满足 $[H,A^i]=A^i$。从而
$$
                 \operatorname{tr}(A^iD)
        =\operatorname{tr}\big(H[A^i,D]\big)=0 ,
$$
因为后一个乘积严格降低 $G$。同理，只要 $A^i,[D,A^i]$ 同时严格降低某份不超过六级的旗，就有此消失。

## 3　第 $6i+1$ 维的两条明确子模

现在设 $i\ge1$，取 $6i+1$ 维空间上的两条链
$$
            e_0,\ldots,e_{4i},\qquad f_0,\ldots,f_{2i-1},
$$
令 $A$ 为同步前移，末端送零。用 $\langle\ \rangle_A$ 表示所列向量生成的 $A$ 子模。令
$$
           U_1=\langle e_{2i+1}+f_i\rangle_A,\qquad
           U_2=\langle e_i+f_0,f_i\rangle_A .
$$

有 $U_1\subset U_2$，因为
$$
       e_{2i+1}+f_i=A^{i+1}(e_i+f_0)+(1-A)f_i .
$$
取包含两者的完整严格降旗，在这两个子模及相应的商中分别按幂零 Jordan 链细化即可。

我们证明对这份旗有 $A^i\notin[\mathfrak b,A]$。设 $[T,A]=A^i$。令 $H_0 e_j=j e_j,\ H_0 f_j=j f_j$。则
$$
                      T=A^{i-1}H_0+C,\qquad [C,A]=0 .
$$
$C$ 在两条链的对角位置分别是 $a(A),b(A)$，非对角位置从 $f$ 到 $e$ 至少前移 $2i+1$ 位，从 $e$ 到 $f$ 至少前移零位。这些下界由每条链首的像必须被原链长对应的幂杀掉直接得到。

在 $U_1$ 中，任何向量的 $e_{3i}$ 和 $f_{2i-1}$ 系数相等。若 $T$ 保持 $U_1$，对 $e_{2i+1}+f_i$ 的像读这两个系数得
$$
                (2i+1)+a_{i-1}=i+b_{i-1}.
$$
非对角修正不进入这两项，因为 $f_i$ 映到 $e$ 时至少为 $e_{3i+1}$，而 $e_{2i+1}$ 映到 $f$ 时已在末端之后。

在 $U_2$ 中，任何向量的 $e_{2i-1}$ 和 $f_{i-1}$ 系数相等。若 $T$ 保持 $U_2$，对 $e_i+f_0$ 的像读这两个系数得
$$
                         i+a_{i-1}=b_{i-1}.
$$
非对角修正分别从 $e_{2i+1}$、$f_i$ 才起。两式相差一，矛盾。

还可得 $A,A^2,\ldots,A^i$ 在全矩阵空间模 $[\mathfrak b,A]$ 后线性无关。若某份非平凡组合是 $[T,A]$，取最低次数 $j$，左边写成 $A^j g(A)$，$g(0)\ne0$。将 $T$ 左乘 $A^{i-j}g(A)^{-1}$ 仍保旗，交换子便成为 $A^i$，与刚才的排除冲突。增加若干个零槽，把它们放在旗的最后，各式仍成立，因任何保旗解都可先限制到原来的空间。

由矩阵迹配对非退化，且 $\mathfrak b^\perp=\mathfrak u$，故
$$
             [\mathfrak b,A]^\perp=\{D:[D,A]\in\mathfrak u\}.
$$
所以对 $n\ge6i+1$，这一份固定旗与固定 $A$ 上就可由一枚 $D$ 同时实现任给的 $\operatorname{tr}(A^jD)$，$1\le j\le i$。这只须解线性方程，若取值与各旗有理，$D$ 也可取有理。

## 4　有限喷射无需提升为真弧

取任意 $\widehat L\in M_n(\mathbb C[[\tau]])$ 满足
$$
          \widehat L^n\equiv0\bmod\tau^\ell,\qquad
          \widehat L=A+O(\tau^2).
$$
这包括所需喷射的任意代表。以下可先允许 $\ell\ge2$。令 $\tau=u^n$，$B=u^{-\ell}\widehat L$，则 $B^n$ 整。取格
$$
          \Lambda=\sum_{a=0}^{n-1} B^a\,\mathbb C[[u]]^n .
$$
它对 $B$ 稳定，也对 $u\mapsto\zeta u$ 的全部 $n$ 次单位根作用稳定。可取
$$
       \Lambda=P(\tau)\operatorname{diag}(u^{-a_j})\mathbb C[[u]]^n,
                 \qquad P\in\mathrm{GL}_n(\mathbb C[[\tau]]) .
$$
为证此式，取最小整数 $a$ 使格落在 $u^{-a}$ 乘标准格内。按单位根平均，取一枚有非零最低项的格向量，只保留模 $n$ 同余于 $-a$ 的幂次，得 $u^{-a}v(\tau)$，其中 $v$ 是 $\mathbb C[[\tau]]^n$ 的本原向量。将 $v$ 延为 $\tau$ 整基。减去第一份生成元的适当整倍数即可从格中分离其余各坐标，余格仍对单位根稳定。归纳即得。只在取完全部坐标后才使用 $B$ 稳定性。

作常数换基使 $P(0)=1$，记 $D=P'(0)$。对 $P^{-1}\widehat L^r P$ 的第 $(b,c)$ 个位置，只有满足
$$
                  n s + a_b-a_c\ \ge\ r\ell                        \tag{2}
$$
的 $\tau^s$ 系数可非零，因为 $B^r$ 对格稳定。按 $a_j$ 从大到小排列基，并按次序排成完整旗。取 $r=1,s=0$ 知 $A$ 严格降旗；取 $s=1$ 知 $[A^r,D]$ 在 $r\ell>n$ 时也严格降旗。后一项用到了给定代表的一次项为零。特别 $\ell>n$ 时 $A,[D,A]$ 已同时严格降旗。

现在对 $i\ell>n$ 计算 $\mu_i$。回到未分歧的格
$$
         \Lambda\cap\mathbb C((\tau))^n
               =Y\mathbb C[[\tau]]^n,\qquad
      Y=P(\tau)\operatorname{diag}(\tau^{-\lfloor a_j/n\rfloor}).
$$
因 $\tau^{-1}\widehat L^i=u^{i\ell-n}B^i$ 保持 $\Lambda$，它也保持这份格。故可用 XXXVII 的基无关公式
$$
      \mu_i=[\tau^0]\operatorname{tr}
       \left(\tau^{-1}\widehat L^i(\tau\,dY/d\tau)Y^{-1}\right).
$$
$P$ 给 $\operatorname{tr}(A^i D)$。对角权的贡献为 $[A^i,D]$ 的各对角项乘常数之和，按 (2) 为零。故
$$
                       \mu_i=\operatorname{tr}(A^iD).              \tag{3}
$$

当 $\ell>n$，把第 2 节代入 (3) 即证 (1) 上界。当 $i\ell>n$ 而 $\ell$ 任意时，还得到一条附加消失条件
$$
                6(i\ell-n)>(n-1)\ell
                        \quad\Longrightarrow\quad\mu_i=0 .
$$
确实 $0\le a_j\le(n-1)\ell$ 由所选格与标准格的包含直接得到。按长度 $i\ell-n$ 的连续整数区间分组，从大到小至多六组。按 (2)，$A^i,[D,A^i]$ 同时严格降这份旗，第 2 节末句适用。这一附加界未主张取等。

## 5　同时达到

给 $r=\lfloor(n-1)/6\rfloor$。若 $r=0$ 只需零表。否则取第 3 节 $i=r$ 的 $A,D$，在 $\tau=0$ 处用有理矩阵弧
$$
           \widehat L(\tau)=(1+\tau D)
                        \big(A-\tau[D,A]\big)(1+\tau D)^{-1}.
$$
中间因子严格降旗，故在整弧上 $\widehat L^n=0$，且 $\widehat L_1=0$。对 $\ell\ge n+1$，由 XXXIX 的真弧格计算，截断后 $\mu_j=\operatorname{tr}(A^jD)$，$1\le j\le r$ 可同时预定。也可在严格下三角次序下以
$(1+\tau D)\operatorname{diag}(1,\tau^{-1},\ldots,\tau^{1-n})$
作稳定格，直接代入 (3) 前的公式。对 $\tau\mapsto s\tau$，每份 $\mu_j$ 依其参数权一乘以 $s$。这就完成 (1)。
