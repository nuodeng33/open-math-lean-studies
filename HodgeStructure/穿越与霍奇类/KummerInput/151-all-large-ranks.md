# 每一个不小于二倍维数的秩都能用，且低阶陈类可统一预选

承[第 150 份](./150-linear-rank.md)。令 X 为光滑连通复射影簇，维数 $d\ge3$，L 为给定丰沛线丛，$h=c_1(L)$。取奇数 $3\le j\le d$，任一整 Chow 类 $\beta\in\mathrm{CH}^j(X)$。

给定**任意整数 $R\ge 2d$**，写 $R=2r+\epsilon$，其中 $\epsilon=0$ 或 $1$。对所有充分大的整数 u，有一份关于 L 斜率稳定的代数向量丛 E，满足
$$
 \boxed{\quad \operatorname{rk}E=R,\quad\det E\simeq\mathcal O_X,\qquad
      c_t(E)\equiv (1-u^2h^2t^2)^{-2r}
                         +(j-1)!\beta\,t^j\pmod {t^{j+1}} .\quad}       \tag{1}
$$
特别是 $c_2(E)=2r u^2 h^2$。可同时给定任意有限批输入，取同一个充分大的 u。这里没有把 u 的下限说成只依赖秩和维数。仍为几何手证。

## 一　把数值事先选好

在第 150 份第一节先把表示同一差的两份向量丛同时加平凡项、再同时充分高扭，使其同秩 n 至少 r 且全局生成。一般 $n-r$ 个截面可以处处独立，因为在一点失败的矩阵余维 $r+1>d$。取商后两份同秩 r，所需首个非零陈类不变。再将负项对偶高扭，选 $2r$ 个一般截面处处生成，同样因为余维 $r+1>d$。按该节换掉负项，得到
$$
             \xi=F-G,\qquad G=\mathcal O_X^{2r},\qquad
            \operatorname{rk}F=2r,\quad \det F\simeq\mathcal O_X .
$$
仍有 $c_i(\xi)=0$ 对 $0<i<j$，$c_j(\xi)=(j-1)!\beta$。以下用 L 本身记扭转，只需充分高幂时的很丰沛性。

取 $b\in\{2,4,6\}$ 使 $u=3k+b$，令
$$
                 N=2k+b,\quad M=3r,\quad q=2r .
$$
则 $N$ 为偶数，$N+k=u$。对三种 b 各按第 150 份第二节先固定一条足够高的完全交曲线 C。仍用 L 记其限制，记 $\ell=\deg L$，$\delta=rb\ell$。增加该处的属要求，取
$$
                \frac{g-1}9>\bigl(r(r+1)+1\bigr)\delta .          \tag{2}
$$
此后再让 k 足够大。选
$$
 f:\mathcal O_X^M\longrightarrow G(k),\qquad
 l:\mathcal O_X^M\longrightarrow F(k).
$$
两份一般满射的核限制到 C 并张 $L^N$，记作 A 和 B。它们秩 r 度 $\delta$，行列式都是 $L^{rb}$。按第 150 份第二节，在该节的初等变换证明中以 r 代替所求核秩、以 $a=2$ 作铅笔矩阵，即得一般 A、B 满足每个非零真低秩子层度数严格为负。秩下降条件用的仍是 $r+1>d$。

偶秩时直接应用该文第三至六节，主部的维数上界和坐标检验均由 (2) 满足。下文处理奇秩。核心是多出的一维既不可成为零度子层，也不可成为零度商层。

## 二　只把第一对换成三项

在 X 上取 M 组线性映射
$$
 \mathcal O_X(-N)\xrightarrow{j_i}\mathcal O_X^{d_i}
                       \xrightarrow{p_i}\mathcal O_X(N).
$$
对于 $i=2,\ldots,M$，$d_i=2$，仍取一般的两个截面组成 $p_i$，$j_i$ 为其标准列，如第 150 份第五节。对 $i=1$，令 $d_1=3$，取 $L^{N/2}$ 的一般截面 s、t，令
$$
          p_1=(s^2,st,t^2),\qquad
          j_1=(t^2,-2st,s^2)^{\mathrm t}.
$$
总复形为
$$
 F^\vee(-u)\xrightarrow{\alpha}\mathcal O_X^{2M+1}
                   \xrightarrow{\gamma}G(u),\qquad
     \alpha_i=j_i l_i^\vee,\qquad \gamma_i=f_i p_i .
$$
各组均有 $p_i j_i=0$。第一组在一点全零的条件仍是两枚截面同时为零，余维二。其余位置仍按该节作秩判定。故一般参数使两端处处取满秩。中间上同调 E 秩 $2r+1$，K 类只是在第 150 份末式加一份平凡线。因此其陈类确为 (1)。

在 C 上各组均取无公共零点的两枚截面。后面 $M-1$ 组给出标准扩张。第一组有
$$
 \ker p_1\simeq (L^{-N/2})^{\oplus2},\qquad
        \ker p_1/\operatorname{im}j_1\simeq\mathcal O_C.
$$
确实两列 $(-t,s,0)^{\mathrm t}$ 和 $(0,-t,s)^{\mathrm t}$ 处处线性独立，在此标记下 $j_1$ 恰为 $(-t,s)^{\mathrm t}$。
因此两条相接扩张
$$
 \begin{split}
 &0\to L^{-N}\longrightarrow \ker p_1\longrightarrow\mathcal O_C\to0,\\
 &0\to\mathcal O_C\longrightarrow
         \mathcal O_C^3/\operatorname{im}j_1\longrightarrow L^N\to0
 \end{split}
$$
在 $H^1(L^{-N})$ 中都给出 $e(s,t)$，至多差非零倍数。第一式已由上面的矩阵直接读出。第二式对偶后用
$\begin{pmatrix}0&0&1\\0&-2&0\\1&0&0\end{pmatrix}$
识别。这份常矩阵同时把 $p_1^{\mathrm t}$ 送到 $j_1$ 并使 $j_1^{\mathrm t}$ 经其逆成为 $p_1$，故两端至多差标量。以下用到的坏集合都是锥，非零倍数不影响选择。

## 三　三处需要避开的扩张

写 $E_C=E|_C$。取第一组和其余组的直和后，按 f 拉回、按 l 的对偶推出，得到过滤及正合列
$$
 \begin{aligned}
          B^\vee&\subset D\subset E_C,\qquad
                  D/B^\vee=\mathcal O_C,\quad E_C/D=A,\\
       &0\longrightarrow B^\vee\longrightarrow D\longrightarrow
                                                  \mathcal O_C\to0,\\
       &0\longrightarrow \mathcal O_C\longrightarrow Y=E_C/B^\vee
                                                   \longrightarrow A\to0 .
 \end{aligned}
$$
其中 $D=\ker(\bigoplus p_i)/\operatorname{im}\alpha$。D 的扩张类只用 B 的第一个坐标作用于第一组的第一条扩张，Y 的扩张类只用 A 的第一个坐标作用于第一组的第二条扩张。

要求

1. D 的扩张不劈开。
2. Y 的扩张沿任何 $A(-Z)\hookrightarrow A$ 拉回都不劈开。
3. $0\to B^\vee\to E_C\to Y\to0$ 沿任何 $Y(-Z)\hookrightarrow Y$ 拉回都不劈开。

其中 Z 遍历次数不超过 $\delta$ 的所有有效除子，包含零除子。这三处充分保证稳定。设 U 是一份非零真低秩的子层，度数非负。看它在各分次中的子层
$$
 J=U\cap B^\vee,\qquad
 Q=(U\cap D)/J\subset\mathcal O_C,\qquad
 P\subset A .
$$
若 J 非零真低秩，$\deg J<-\delta$，因而总度数严格负。若 J 满秩，则非负度数要求 $J=B^\vee,P=A$，且因 U 不是满秩，$Q=0$。这样 $U/J$ 劈开了 Y，违背第二项。所以 J 为零。

若 P 非零真低秩，度数再次为负。若 P 为零，则 Q 必为整份结构层，违背第一项。于是 P 满秩。当 $Q=0$ 时，Y 在 P 上劈开且 $A/P$ 长度不超过 $\delta$，违背第二项。当 Q 为秩一时，U 在 Y 的像满秩，余商长度也不超过 $\delta$，违背第三项。这两步都用第 150 份第三节的支撑除子包含。

## 四　所需条件能同时取得

写 $\omega=\omega_C$。通过分别改变 f 和 l 的源基，可以同时要求
$$
 \begin{array}{c|c|c}
    \text{定义域}&\text{使用坐标}&\text{像维数下界}\\\hline
   H^0(\omega\otimes A)&A\text{ 的第一坐标}&(g-1)/3\\
   H^0(\omega\otimes B)&B\text{ 的第一坐标}&(g-1)/3\\
   H^0(\omega\otimes A\otimes B)&A,B\text{ 的第二坐标之积}&(g-1)/9 .
 \end{array}
$$
理由同第 150 份第四节。每一行把允许的全部坐标列出后联合单射，分别有 $M,M,M^2$ 份。三个定义域的维数分别是
$r(g-1)+\delta,\ r(g-1)+\delta,\ r^2(g-1)+2r\delta$。
每行的所需秩条件是两个一般线性群的乘积上的非空开集，故能同时取得。

先在第一组选择铅笔。在每个指定的坐标方向，应用第 150 份第四节的微分证明，将其中的 N 换为 $N/2$。所需线性空间的维数均有独立于 k 的上界。于是能使 D 的类非零。也能使 Y 的扩张类避开第 2 项的全部坏类，因为其闭包的维数至多 $(r+1)\delta$，严格小于 $(g-1)/3$。两项各给铅笔空间上非空的开条件，故可以同时满足。此后固定第一组和第三组至最后一组。

只变动第二组。此时 Y 固定，第三项所用的扩张类在 $H^1(Y^\vee\otimes B^\vee)$ 中依下列顺序变动。

1. 第二组的 $e(s_2,t_2)$ 由 A 和 B 的第二坐标作用，得 $H^1(A^\vee\otimes B^\vee)$ 中的类。
2. 沿 $Y\twoheadrightarrow A$ 拉回，再加上由其它组决定的固定扩张类。

为核实第二步，可写 $Y=(\mathcal O_C^3/\operatorname{im}j_1)\times_{L^N} A$，用的是 A 的第一坐标。先把第一组的
$0\to L^{-N}\to\mathcal O_C^3\to\mathcal O_C^3/\operatorname{im}j_1\to0$
沿左投影拉回。
其余各组沿右投影再取各自的 A 坐标拉回标准扩张。取这些扩张在共同底丛 Y 上的纤维积，正是 $\ker\gamma$ 到 Y 的扩张。随后沿 $(L^{-N})^M\twoheadrightarrow B^\vee$ 推出，便得到所述和式。

第 1 步的像的闭包维数至少 $(g-1)/9$。第 2 步的拉回是单射，因为 $\operatorname{Hom}(\mathcal O_C,B^\vee)=0$。但第三项的全部坏类闭包维数至多 $\bigl(r(r+1)+1\bigr)\delta$，由 (2) 严格较小。故可使第三项成立，证明曲线上确有稳定选择。

按第 150 份第五节，限制截面的次数现在是 $k,N,N/2$，都可充分大。这给出全空间稳定丛。三种 b 和任意有限批输入同时取最大下限，即得 (1) 对全体充分大的 u 成立。
