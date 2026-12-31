# 厚化检验 I　导出过滤限制在所有上同调次数中的精确核

**独立工作手证。** 核心在于把映到过滤复形本身与映到总上同调的过滤像分开。下文使用前者。只检测一份类在厚化上的消失，不由此假定其有 K 理论原像。

令 $X$ 光滑连通复射影，复维数 $n\ge1$，$L$ 很丰沛。$B\in|L^d|$ 为任一光滑成员，$d$ 充分大，$U=X\setminus B$。$m\ge1$ 是厚度，$T=mB$。用 $\widehat{\mathrm{dR}}_T$ 表示对 $\mathbb C$ 的 Hodge 完备导出 de Rham 复形，$\mathcal F^p_m=F^p\widehat{\mathrm{dR}}_T$。取 $1\le p\le n$，记
$$
             P_B^i=\ker\{H^i(X,\mathbb C)\longrightarrow H^i(B,\mathbb C)\}.
$$
则自然箭头
$$
          r_{m,p}^i:F^p H^i(X,\mathbb C)
                              \longrightarrow\mathbb H^i(T,\mathcal F_m^p)
$$
有如下核。$i<n$ 时为零；$i=n+s$，$0\le s\le n$ 时为
$$
           \boxed{\quad
                \ker r_{m,p}^{n+s}
                       =F^{\,s+m\max(p-s,0)}P_B^{n+s}.
                                                   \quad}                 \tag{1}
$$
可统一取 $d$ 对全部 $m,p,i$ 有效。特别：

- 中次 $i=n$ 时核恰为 $F^{mp}P_B^n$。$n=2p$、$m=2$ 时精确等于 $H^{n,0}(X)$，原先的 $F^{p+1}$ 包含可加强。
- 对**任意** $1\le p<n$、$i=2p$，一份二倍厚化就在所有复 $(p,p)$ 类上单射。若 $2p\ge n$，核为 $F^nP_B^{2p}$，无 $(p,p)$ 向量；若 $2p<n$，核本来就是零。取三倍厚化后在整个 $F^p H^{2p}(X)$ 上单射。
- $p=n,i=2n$ 时所有厚度的限制都为零，与 (1) 相符。不能将上一条的 $p<n$ 略去。

## 一　导出过滤与三角形

写 $I=\mathcal O_X(-B)$。在 $X$ 上视支撑于 $T$ 的复形为其推前。令 $A=\Omega_X^\bullet$，$\widehat A$ 为沿 $B$ 的形式完备。后者也等于沿 $T$ 的完备。因 $T$ 是局部完全交，可用下列过滤模型
$$
              (\mathcal F_m^p)^j
                     =I^{m\max(p-j,0)}\widehat\Omega_X^j .
$$
关于过滤名称可参阅 [Bhatt 的构造 4.7 和定理 4.10](https://arxiv.org/pdf/1207.6193#page=8)。其一般定理对底层复形给比较，不可仅由此断言任一奇异簇上均逐层同构。这里可直接用 Cartier 方程 $h=f^m$ 核验。取 Koszul 代数 $\mathcal O_X[\epsilon]$，$\deg\epsilon=-1$，内微分将 $\epsilon$ 送到 $h$。在导出 de Rham 模型中置 $z=d_{\rm dR}\epsilon$，总次数零、过滤次数一。完备后的局部模型为 $\Omega_X^\bullet[[z]][\epsilon]$，总微分满足
$$
                           D\epsilon=h+z,\qquad Dz=-dh .
$$
令 $\epsilon=0,z=-h$ 得到上述模型，沿 Cartier 方程的单位换元也兼容。按过滤逐级核验时，$z$ 与 $\Omega_X^1$ 都给权一，$\epsilon$ 权零。每一层先保留 $\epsilon\mapsto h$ 的 Koszul 微分，再按普通形式次数取过滤。每份 Koszul 对只有商 $\Omega_X^j/h\Omega_X^j$ 留下；乘 $(-h)^{p-j}$ 同构到相应的 $I^{m(p-j)}\Omega_X^j/I^{m(p-j+1)}\Omega_X^j$。故关联分次比较为拟同构。完备性给出各过滤层比较。这个计算保留了从 $X$ 光滑源来的自然映射。

令
$$
       K=\operatorname{Fib}(A\to\widehat A),\qquad
       K_p=\operatorname{Fib}(\Omega_X^{\ge p}\to\mathcal F_m^p).
$$
纤维三角形给 $K_p\to K\to D$，其中
$$
                    D^j=
       \begin{cases}
           \Omega_X^j(-a_jB),&0\le j<p,\quad a_j=m(p-j),\\
           0,&\text{其它}.
       \end{cases}                                                       \tag{2}
$$
确实两边低次商的箭头逐项满射，通常的严格核就是 (2)。微分为普通外微分，末端截断；$a_{j+1}\le a_j-1$ 保证其良定。$\mathbb H^i(K)=H_c^i(U)$。光滑射影 $X$ 上的 Hodge–de Rham 退化使 $\mathbb H^i(\Omega_X^{\ge p})\to H^i(X)$ 单射。因此所求核作为 $H^i(X)$ 的子空间就是
$$
              \operatorname{im}\left[
                 \ker\{H_c^i(U)\longrightarrow\mathbb H^i(D)\}
                            \longrightarrow H^i(X)\right].               \tag{3}
$$
这一步没有要求 $T$ 上的过滤谱序列退化。

## 二　把紧支撑到低次核的箭头落实为普通层映射

记 $G_N=\Omega_X^\bullet(\log B)(-NB)$，$N$ 正整数。$G_N\to G_1$ 为拟同构，且 $\widehat G_N$ 无上同调。局部在法向参数 $f$ 上，以 $(df/f)$ 和水平形式写出，$f^j$ 层的法向微分为乘 $j$，$j\ge N>0$。相应的两列由除以 $j$ 收缩。对形式完备可逐层取逆极限，或在局部形式坐标中按幂级数逐项收缩。$G_1$ 正是 $A\to\Omega_B^\bullet$ 的核，$\widehat A\to\Omega_B^\bullet$ 的核是无上同调的 $\widehat G_1$。后两点也给 $K\simeq G_1$。

取 $N>mp$ 充分大，则 $G_N$ 在所有低次中包含于 $D$ 对应项。通过
$$
          \operatorname{Fib}(G_N\to\widehat G_N)
                         \longrightarrow K \longrightarrow D
$$
计算 (3) 中第一箭头。最左纤维投到 $G_N$ 为拟同构，向 $K$ 的箭头也是拟同构。形式完备一边在低次商里为零，因为 $N>mp$。所以到 $D$ 的复合就是 $G_N$ 在低次中的普通包含再截断。引入这个纤维排除了只凭形式消失便假定存在相容零同伦的问题。$N$ 可以随 $B,m,p$ 再加大，不是原题的厚度。

## 三　逐行 Serre 配对

取 $d$ 充分大。所有 $D^j$ 在层上同调次数 $<n$ 均消失，由 Serre 对偶和固定的 $\Omega_X^{n-j}$ 正扭转消失得到。可再让 $N$ 足够大，使 $G_N^j$ 对每个 $j$ 也只有第 $n$ 行，因固定 $B$ 后对数形式丛已固定。于是二者的超上同调分别是第 $n$ 行的普通复形上同调。

$i<n$ 时由弱 Lefschetz 已得结论。$i=n+s$ 且 $s\ge p$ 时 $\mathbb H^i(D)=0$，(3) 给 $P_B^i$ 全体。这里 $H^i(X)=F^sH^i(X)$，故符合 (1)。现在设 $0\le s<p$，$q=n-s$。映入 $\mathbb H^i(D)$ 的类为零，当且仅当它在 $H^n(D^s)$ 的代表与全部
$$
    \eta\in H^0(X,\Omega_X^{q}(a_s B)),\qquad d_{\rm dR}\eta=0
                                                                         \tag{4}
$$
配对为零。

确实只需检验代表是否属于上一微分的像。按 Serre 对偶，上一微分的转置是 (4) 的外微分，允许一个整体符号。若 $s=0$ 则顶次自动闭合。若 $s>0$，用 Leibniz 法则和 $a_{s-1}\ge a_s+1$，与上一步的乘积是正则的 $(n-1)$ 次形式，$d\eta$ 的极点也在 $a_{s-1}$ 内。$H^n(\Omega_X^{n-1})\to H^n(K_X)$ 的诱导外微分由光滑射影 Hodge–de Rham 退化为零。因此配对满足所述分部积分；有限维线性代数给充要性。这里没有把外微分误当成 $\mathcal O_X$ 线性算子。

这份 Serre 配对正是 $H_c^{n+s}(U)$ 与 $H^{n-s}(U)$ 的紧支撑配对，至多差前后一致的惯例常数。可用
$$
        G_N\ \otimes_{\mathbb C}\
        \Omega_X^\bullet(\log B)((N-1)B)
                          \longrightarrow G_1
$$
的楔积计算。第二因子含上述 $\eta$，且普通对数复形到它为拟同构，按非零负法向幂逐层收缩即可。在第 $n$ 行中只须取 $G_N^s$ 的代表和全局闭形式相乘，取值在 $H^n(K_X)$。积分边缘箭头为通常 Serre 迹。这也验证了低次核箭头的对偶对应的是实际补集上的闭形式类。

## 四　闭形式的实际像与结论

置 $c=q-a_s+1$。以通常的极点复形
$$
          \mathcal P_c^j=
            \begin{cases}
             \Omega_X^j((j-c+1)B),&j\ge\max(c,0),\\
             0,&\text{其它}
            \end{cases}
$$
计算 $\Omega_X^{\ge c}(\log B)$。包含为拟同构。局部按对数法向基 $df/f$ 展开，相对于对数子复形，多出的每一份负法向幂 $f^{-u}$、$u>0$，其水平 $j$ 次项和带 $df/f$ 的下一次项允许范围完全相同，最高幂上法向箭头为乘 $-u$。用对数极点阶下降过滤逐层消去即可。$c\le0$ 时从零次开始，没有零次的法向项，证明仍成立。

每一项有正扭转，故于所取高 $d$ 下均无正次层上同调。所以 (4) 在 $H^q(U)$ 的像正是 $F^c H^q(U)$，包括 $c\le0$ 时的全空间。这里用的是光滑补集的对数 de Rham 描述和退化。按混合霍奇结构的完美对偶，(3) 中第一箭头的核正为
$$
         F^{\,n-c+1} H_c^{n+s}(U)
                        =F^{s+a_s}H_c^{n+s}(U).
$$
再由 $H_c^{n+s}(U)\to H^{n+s}(X)$ 的过滤严格性得到 (1)。整个 $d$ 的取法只需保证固定有限多份普通形式丛对所有正的 $B$ 扭转消失，与 $m$ 无关。

## 五　检验的边界

若只看 $\mathbb H^i(T,\widehat{\mathrm{dR}}_T)$ 中的过滤像，任一厚化都退回 $H^i(B)$，不可能有上述单射。这里保留的额外信息是原类在过滤复形的**超上同调**中的具体限制。若要由这份信息取得代数循环，还需要将其来自原簇的整或有理代数输入加以判定，并且不能把在厚化上找到一份 K 理论拟原像直接视为已经提升到 $X$。

相同证明还允许在 $j<p$ 处将 $m(p-j)$ 换为任意严格递减的正整数列 $a_j$。在 $s<p$ 的核中只出现一个数 $s+a_s$。这是过滤复形的陈述，只有原本的 Cartier 厚化列已经在第一节给出相应的导出几何解释。
