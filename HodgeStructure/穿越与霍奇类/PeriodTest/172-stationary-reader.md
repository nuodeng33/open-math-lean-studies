# 不要求先有极点几何　从原簇双数丛直接得到静止的一阶层族

工作手证。$X$ 光滑连通复射影，$P$ 为双数 $X[z]/z^2$ 上的实际丛，$U$ 是全局自同态且 $U^3=0$。设 $E=P/zP$，$n=U\bmod z$ 在泛点**只有长二块**。于是 $n^2=0$ 在全簇成立。先假设层核 $K=\ker n$ 是 $E$ 的子丛，记
$$
                    I=E/K,\qquad f:I\hookrightarrow K,\qquad
                    Q=K/fI .
$$
这里 $f$ 仅须为层单射。它在泛点为同构，允许有任意余维的跳跃。子丛条件可经泛核图闭包的光滑射影修改达到，以下若用修改则相应消去条件和参数空间也在修改上检验。

**结论。** 存在真实态射 $V:I\to K$ 及 $h:K\to Q$，满足 $h f=\bar V$。在 $C=\mathbf P^1_s$ 上用齐次化的两项复形
$$
 \mathcal E=\left[I\boxtimes\mathcal O_C(-1)
                   \xrightarrow{\,f-sV\,} K\boxtimes\mathcal O_C\right],
                                                                    \tag{1}
$$
右项在零次。它在零点附近是平坦族，在 $D=(s^2=0)$ 上有指定识别到 $Q_D$
$$
                   \tau(k+s k')=\bar k+s(\bar k'+h k).
$$
取 [170](./170-pole-sheaf.md) 的相对读数及边界 $\partial$。对每个消去所有代数类的互补 $(\dim X-p,\dim X-p)$ 复泛函 $\lambda$ 有
$$
       \Theta(\mathcal E,Q,\tau)
              =\pm\partial\big(\lambda([z]C_p(P,U))\,ds\big).           \tag{2}
$$
计算 (2) 不需要贝蒂有理性。特别它保留高余维的全部插入迹，不限于第一陈类。若 $Q$ 的生成框架是半正规点，则和 170 一样，对贝蒂有理读数得到有理代数性。

## 一　抽出第二种扩张

按 [146](./146-square-zero.md) 取光滑分裂及记号
$$
 E=K\oplus I,\quad
 \bar\partial_E=\begin{pmatrix}\bar\partial_K&\rho\\0&\bar\partial_I\end{pmatrix},
 \quad n=\begin{pmatrix}0&f\\0&0\end{pmatrix},\quad
 \bar\partial_P=\bar\partial_E+z\beta,\quad U=n+zT .
$$
$U^3=0$ 给 $fT_{21}f=0$，故 $T_{21}=0$，因为 $f$ 泛点同构。定义 $A=T_{11},B=T_{22},\gamma=\beta_{21}$。有
$$
          \bar\partial A=f\gamma,\qquad
          \bar\partial B=-\gamma f,\qquad
          \bar\partial\gamma=0 .
$$
因此在 $M=I\oplus K$ 上取
$$
 \bar\partial_M=\begin{pmatrix}\bar\partial_I&\gamma\\0&\bar\partial_K\end{pmatrix},
 \quad i=\binom10,\qquad q=(0,\ 1),\qquad
               a=\binom{B}{f},\quad b=(f,\ A).
$$
这里 $\binom{B}{f}$ 表示首项为 $B$、第二项为 $f$ 的列。各箭头均全纯，按 GAGA 为代数箭头，且
$$
     0\to I\xrightarrow i M\xrightarrow q K\to0,\qquad
                   q a=b i=f,\qquad V=b a=Af+fB .
$$
沿 $b$ 再模 $fI$ 因子分解成 $h q$，得 $h:K\to Q$，即光滑式 $A\bmod fI$ 给出的真实箭头。特别 $h f=\bar V$，所以 $\tau$ 消去 (1) 的像。因 $f$ 泛点同构，缩到 $s=0$ 的开邻域，每根参数纤维上 $f-sV$ 仍为层单射，余核平坦。$\tau$ 模 $s$ 为同构，故为同构。

## 二　把两条带扭层的列换成两条丛列

沿 170 的 (5) 计算，将外积的两项先扣去。余下在 $K_1(X\times D)$ 中是一条闭路，由常值列 $0\to I\to K\to Q\to0$ 与移动列 $f-sV,\tau$ 的两条加性同伦比较得到。以下所有丛和层均拉回到 $D$。

设 $i_s=i-sa,\ q_s=q+s b$。由 $q a=b i$，有 $q_s i_s=0$，且
$$
                     0\to I\xrightarrow{i_s}M
                                \xrightarrow{q_s}K\to0                \tag{3}
$$
短正合。可直接模 $s$ 检验两枚矩阵的满秩。以 (3) 为上行，下行取 $0\to K\to K\oplus K\to K\to0$，按第二坐标包含、第一坐标投影。取两行间的三个竖箭头
$$
              f-sV,\qquad (q_s,b),\qquad 1_K .
$$
因为 $b i_s=f-sV$，方块交换。三个竖箭头均单，余核分别为 $Q,Q,0$。中间余核到 $Q$ 的映射是
$$
                   (x,y)\longmapsto \bar y-h(x-sy).
$$
限制到第二坐标得到 $\tau$，所以余核间使用的恰是恒等识别。

中间竖箭头由常值列作 $K\oplus K$ 的一次初等上三角换基得到，余核映射也按同一换基。其加性同伦与常值列相差的 $K_1$ 类为零，因为初等换基保持一份过滤并在各分次恒等。于是比较此图与 $s=0$ 的图，余核对应的闭路恰为 (3) 相对常值列的闭路，整体号取决于边界方向。这里用的是 $K$ 理论短正合列可加性的相容性，可将两行和余核行合成正合的三乘三图，按先横后竖与先竖后横展开，公共项及其同伦彼此约去。

## 三　两条丛列的闭路恰好读回原系数

把 (3) 和常值列分别作 [150](./150-two-sequences.md) 的 Rees 推出，沿独立的两张 $\mathbf P^1$ 在零点粘分次、在一点粘共同中项。给出双数 $D$ 上两节点曲线的实际丛。其 $H^1(\mathcal O)$ 的 $ds$ 分量就是上述丛列闭路沿 $K_1$ 取到的 $ds$ 分量。

详细地，每份推出的丛有核 $I\otimes\mathcal O(1)$、商 $K$。各分量扣去这份分次直和，再用推出列的加性同伦，在两个节点分别限制。零节点两边都是带指定分裂的同一分次列，所以没有闭路；另一节点得到 (3) 及常值列的两份加性同伦的差。正规化图到普通 $\mathcal O$ 的比较用结构层的两项正规化正合列，边界 $(1,0)$ 给 $H^1(\mathcal O)$ 的一组基。取迹与该边界相容。此处 $s$ 只是一枚双数，未应用需要真实参数开集的 149 的代数性结论。

在 (3) 的光滑适配基取
$$
                  H_s=\begin{pmatrix}1-sB&0\\-s f&1-sA\end{pmatrix}.
$$
第一列为 $i_s$，第二列经 $q_s$ 给恒等。常值列的适配基为恒等。沿 $X$ 在 $I,K$ 上各取 Chern 联络的 $(1,0)$ 部分，直和记作 $\nabla$。在 $s=0$，两分量该联络在节点严格相合。在两张分量上，变化类的内部代表严格上三角，因为分次丛完全不动；其与上三角 Atiyah 幂的迹为零。只有中项粘合的一阶矩阵有贡献。按 150 的正规化两项复形计算，得到除统一号以外的
$$
  \frac1{p!}\operatorname{Tr}\left(
         \begin{pmatrix}B&0\\f&A\end{pmatrix}
           \begin{pmatrix}F_I&[\nabla,\gamma]\\0&F_K\end{pmatrix}^{p}
                         \right).                                   \tag{4}
$$

最后直接展开原来 $P$ 上的 $[z]C_p$。因 $T_{21}=0$，$T$ 项只有 $A,B$ 的两个对角贡献。其余项是
$$
          \frac1{p!}\sum_{i+j=p-1}
                       \operatorname{tr}\big(
                         f F_I^i[\nabla,\gamma] F_K^j
                                            \big).
$$
这是因为外侧的 $n$ 只含 $f$，原来的 $E$ 上曲率是上三角，故必须取 $[\nabla,\beta]$ 的左下角。两部分之和逐项就是 (4)，没有要求 $V=0$。由此证明 (2)。

## 四　半正规检验

若 $Q$ 的充分高扭框架处半正规，用 170 第三节即可。式 (1) 若只在零附近平坦，可先在邻域取充分高扭的相对生成基，使其在 $D$ 上按 $\tau$ 等于常值基。这只需在零附近给零次直像丛选基并指定一次喷射。由射影 Quot 的适当性把这份态射延至整张 $C$。新普遍商与 (1) 仅可能在零以外的有限点不同，按 171 的开外支撑消去，对 $\Theta$ 没有影响。于是所有 142 的互补有理检验都为零，故贝蒂有理的原读数为有理代数类。

这个步骤没有先把原读数放到预知的循环上。它把原簇上的双数丛及三次零算子换成了原簇上一条真实的参数曲线，且被检验的是另一份扭层 $Q=\ker n/\operatorname{im}n$ 的框架。不能把 Quot 半正规性当作已经给出的事实。
