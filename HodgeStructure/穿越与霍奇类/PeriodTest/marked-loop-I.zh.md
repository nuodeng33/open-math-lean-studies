# 有限标记的闭路 I　把边界取迹后只需一次线性检验

**工作手证。** 本页与后页使用 W1162、W1166–1170 的记号。这里只对一份事先给定的代数族中哪些输入会被检出给出精确结论。给定任意有理霍奇类时，产生一份命中该类的代数族仍是独立问题。

取 $M=2n$，$X^M$ 光滑连通复射影，$S=\mathbb P^a$ 为极化 $L$ 的完整线性系，$S^{\rm sm}$ 为光滑参数，$U\subset S^{\rm sm}$ 非空连通 Zariski 开。记
$$
   \mathcal Y\subset X\times S,\qquad p:\mathcal Y\to X,\quad q:\mathcal Y\to S .
$$
给定 $\mathcal B\subset\mathcal Y_U$，纤维纯维数 $n-1$，允许可约。可额外并入更低维部分。缩小到一份稠密开部使相关群形成局部系统，所有顶维不可约分量局部标记，基本类沿标记平坦，标记的置换像为有限群 $F$。可从相对 Hilbert 族经有限 étale 多截面取全部共轭的并，重复分量只保留一枚。无须假设分量光滑、不交或单标记本身单值。固定 $y\in U$，此处不要求 $y$ 很一般。

对 $Y=Y_y,B=B_y$ 写
$$
 \begin{aligned}
  V&=H^{M-1}(Y)/H^{M-1}(X),&
  P&=\ker\{H^M(X)\xrightarrow{\,h\cup-\,}H^{M+2}(X)\},\quad h=c_1(L),\\
  D&=\bigoplus_{B_i}\mathbb Q[B_i],&
  Z&=\{(\lambda,z)\in H^M(X)\oplus D:i^*\lambda=jz\}.
 \end{aligned}
$$
$j$ 为忘支撑。以下系数默认有理，需要时再作复化。W1167 的两个列给
$$
     0\longrightarrow V\longrightarrow E_B\longrightarrow Z\longrightarrow0,\qquad
     0\longrightarrow V\longrightarrow E_0\longrightarrow P\longrightarrow0 .
$$
$E_0$ 是第一列对 $P\oplus 0$ 的原像。群 $\pi_1(U,y)$ 在 $Z$ 上只置换标记，$Z$ 的第一坐标恒定。

## 一　每份单值边界都具有一份平坦伴随提升

任取 $z\in D^F$。它是各标记轨道和的线性组合。每份轨道和由一份 $\mathcal Y_U$ 上的代数循环给出，必要时先取有限 étale 标号盖上的相应族，再推回除以次数。闭到 $\mathcal Y$ 得到余维 $n$ 循环 $\bar Z$。按[射影丛公式](https://stacks.math.columbia.edu/tag/02TX)，置 $t=q^*c_1(\mathcal O_S(1))$，有
$$
        [\bar Z]_{\mathrm{CH}}=\sum_{k=0}^{a-1}t^kp^*\Gamma_k,\qquad
        \Gamma_k\in CH^{n-k}(X)_{\mathbb Q}.
$$
记 $\Phi(z)=\operatorname{cl}(\Gamma_0)\in A^n(X)$。在去掉一张不经过 $y$ 的参数超平面后的 $U'$ 上，$t$ 为零。故 $p^*\Phi(z)$ 与 $z$ 的整体带支撑循环类在 $\mathcal Y_{U'}$ 上的绝对像相等。由同伦拉回的长正合列
$$
 \begin{split}
  H^M(X\times U',\mathcal Y_{U'}\setminus\mathcal B)
    &\longrightarrow H^M(X\times U')\oplus H^M_{\mathcal B}(\mathcal Y_{U'})\\
    &\longrightarrow H^M(\mathcal Y_{U'})
 \end{split}
$$
可同时提升两项，符号规定末箭头为第一项的限制减第二项忘支撑。限制到纤维就给一枚 $E_B$ 内的平坦向量 $e_z$，端点 $(\Phi(z),z)$。因 $\pi_1(U',y)\twoheadrightarrow\pi_1(U,y)$，它被整个群固定。这里没有把每份纤维上的某个原像拼成局部系统，而是先取整体相对上同调中的一枚原像。

当 $E_0^{\pi_1(U)}=0$ 时，这份向量及其绝对像与闭包、切片和提升的全部选择无关。同边界的两份不变量之差正好在普通相对群内。充分高次的完整族由 W1169–1170 或独立的铅笔限制满足此消失。实际上不靠混合固定部分定理也能得到这份提升为有理霍奇类，做法是把 $[\bar Z]$ 的 Chow 等式在纤维上限制，所得 $z$ 与 $\Gamma_0|_Y$ 有理等价。若 $y$ 很一般且 $n\ge2$，可用 W1166 消掉代数等价差。任意 $y$ 的霍奇性另可由整体混合结构严格性给出，见后页。用于闭路判读时不需要霍奇性。

## 二　真正必需的是哪一份核

任取 $g\in\pi_1(U,y)$，线性作用记作 $g_V$。对 $P$ 定义
$$
 \partial_g:P\longrightarrow V/(g_V-I)V,\qquad
 \partial_g(\lambda)=[(g-I)\tilde\lambda]
$$
其中 $\tilde\lambda$ 是 $E_0$ 内任一提升。此式良定，而且 $\ker\partial_g$ 正是 $E_0^g$ 的绝对像。对 $z\in D^F$，$i^*\lambda=jz$，有严格等价
$$
 \boxed{\quad\exists e\in E_{B,\mathbb C}^g\text{ 映到 }(\lambda,z)
 \quad\Longleftrightarrow\quad
 \lambda-\Phi(z)\in(\ker\partial_g)_{\mathbb C} .\quad}                 \tag{1}
$$
直接减去 $e_z$ 即可。复数系数的 $z$ 用复线性延拓。由此可见

* 若要从给定边界唯一读回绝对像，充要条件是 $\partial_g$ 单射。不必预设 $g_V=I$。若 $g_V=I$，只需检验端点任一提升的位移是否为零，结果与提升选择无关。
* 若只要推出任意有理 $\lambda$ 的代数性，精确的充分必要条件是 $\ker\partial_g\subset A^n(X)$。必要性在 $z=0$ 上已经成立。即使 $z$ 用复系数也足够，因为有理子空间的复化与有理点相交正好是原子空间。
* 若输入已知为有理霍奇类，且 $z$ 有理，只需 $\ker\partial_g\cap \mathrm{Hdg}^n(X)\subset A^n(X)$。若容许复系数边界，仍可先对有理 $\lambda$ 解 (1) 的有理线性方程组，取得一份有理 $z$ 和有理提升。
* 因为 $E_0$ 来自 $S^{\rm sm}$，上述检验对同一条完整参数底闭路在 $U$ 中的每个代表都一样。即使只要求在某一个代表上的复位移属于 $(g_V-I)V_{\mathbb C}$ 也足够。无需让一份有理霍奇提升沿路保持型别。

当 $D^F$ 换成只由 $g$ 固定的 $D^g$ 时，不能由此推断每个标记都具有全局平坦伴随提升。下一页在不先合并输入边界的条件下，给出一条依赖这一有限族的实际闭路，代替手工取迹。
