# 在曲线族的临界维数，普通上同调的非零限制已经强迫一份代数对应

固定光滑射影 K3 曲面 $S$，极化 $h$，$V=h^\perp\subset H^2(S,\mathbb Q)$，假定霍奇群是满 $\operatorname{SO}(V)$ 且 $\dim V=21$。特别 Picard 数一。取 $1\le b\le10,\ m=2b$。设 $B$ 为 $b$ 维不可约参数簇，在它的一般点给 $m$ 条分别映到 $S$ 的光滑射影连通曲线，允许曲线不同，允许常值映射。取相对乘积的光滑射影模型 $X$，使每个槽仍有态射 $g_i:X\to S$。如果
$$
      \boxed{\quad\bigwedge^m V\longrightarrow H^{2m}(X,\mathbb Q),
       \quad a_1\wedge\cdots\wedge a_m\longmapsto
           \operatorname{Alt}\prod_i g_i^*a_i\quad\text{非零},\quad}   \tag{1}
$$
则 $S$ 的**指定 Kuga–Satake 对应为有理代数**。

这里完全不预设二十一阶行列式已有代数循环，甚至不要求 (1) 的像里先有任何非零霍奇类。由证明可将 (1) 换为整个 $V^{\otimes m}$ 的像中有非 Tate 霍奇成分。更一般地，若 $m>2b$，同一模型上 $V^{\otimes m}$ 的像恒为零。

本份接[第九十五份](./95-curve-limit.md)和另一条路线在一维底上的顶次数 Gysin 论证。新增的步骤是同时取出**每一条曲线自身**的固定一次部分，再用一张来自整族的代数对应检验哪一份实际参与了杯积。在下一份中明确给出逆命题及其与已有环形构造的关系。以下为几何手证。

## 一　选择完整的模型

可以对 $B$ 作泛有限的支配换底，并取光滑射影模型。每个移动曲线的像是一点或一条曲线。若为曲线，向 $S$ 的一维闭子概形的参数空间作图闭包，必要时解消底，使所有极限也落在维数至多一的闭集内。具体可用像曲线作为约化除子，它在固定线性系中变动，把该线性系的坐标加入底的图即可。若为点，则用 $S$ 的坐标。每一侧取相应的光滑射影紧化
$$
          q_i:Y_i\longrightarrow B,\qquad f_i:Y_i\longrightarrow S .
$$
保留稠密开部 $U$ 上的光滑适当曲线族及全部态射。因而每个 $f_i$ 将 $q_i$ 的**全部**纤维映入曲线或点，包括可能的高维例外纤维。使 $X$ 在 $U$ 上是各侧的相对乘积，另取图闭包及解消保证有到各侧的态射。以上换模型不损失 (1)，因为光滑射影簇间泛有限支配态射的拉回单射，比较两个模型可用共同图解消。各坐标拉回在共同解消上一致。记 $q:X\to B$。

取 $U$ 中极一般 $t$。写 $H=H^1(\operatorname{KS}(V(1)),\mathbb Q)$，$\mathcal L_i=R^1 q_{i*}\mathbb Q$。记
$$
 W_i\subset H^1(Y_{i,t},\mathbb Q)
$$
为所有从 $H$ 来的有理一次霍奇态射的像之和。适当有限 étale 换底后，$W_i$ 来自 $H^1(Y_i)$。这里的换底允许在 $U$ 之外分歧，再按上段作光滑模型。

详证如下。在 $U$ 的万有覆盖平凡化局部系统。对任一有理线性映射，其为霍奇映射的条件是全纯滤过条件，给闭解析集。去掉可数多个真闭解析集并计入搬运，故在一般基点存在的全部霍奇映射，可沿任意路径继续为霍奇映射。只需这种解析意义的极一般点。于是这些映射的空间承受单值，单值保持整格以及由两侧极化给出的正定型。正定性也可由 $(0,0)$ 映射空间的极化看出。故作用有限，一次有限换底可使全部 $W_i$ 成为常值。由 Deligne 全局不变循环定理，每一 $W_i$ 属于 $H^1(Y_i)$ 的限制像。这一调用使用紧化后的整簇，见 [de Cataldo 定理 1.2.2](https://www.math.stonybrook.edu/~mde/MyPublishedPapers/PCMI_2015_Lecture_Notes.pdf)。

## 二　把固定部分分出来，保留奇异纤维

取 $H^1(Y_i)$ 中一份有理霍奇子结构 $A_i$，限制同构到 $W_i$。这用纯极化霍奇结构的半单性。纤维上的辛配对限制到 $W_i$ 非退化。现在有**整个底**上的分解
$$
                \mathcal L_i=\underline W_i\oplus\mathcal K_i,\qquad
                         (\mathcal K_i)_t=W_i^\perp .                    \tag{2}
$$
构造时由 $A_i$ 的全局一次类给第一份常值层到 $\mathcal L_i$ 的箭头。反向箭头对 $a\in A_i$ 先杯积 $a$，再沿 $q_i$ 取迹。这里使用光滑复流形之间的适当映射的 Verdier 对偶迹
$$
       Rq_{i*}\mathbb Q \longrightarrow \mathbb Q_B[-2].
$$
它是常值层的单位映射在对偶下按两边实维差平移所得，不要求每一条纤维光滑或等维。在光滑开部上就是沿曲线积分。与 $a$ 杯积后为 $Rq_{i*}\mathbb Q\to\mathbb Q_B[-1]$，给出 $\mathcal L_i\to\mathbb Q_B$。对全部 $a$ 合用，再以 $W_i$ 上的辛型还原。这两箭头在常值层上的复合于一点为恒等，故在连通底上恒为恒等。得 (2)。

对 $v\in V$ 写 $\alpha_i=f_i^*v$。它在 $q_i$ 的每一纤维都为零，因为已在相应代数曲线上为零。按 [proper base change](https://stacks.math.columbia.edu/tag/09V4) 和截断三角，有提升及投影
$$
 \alpha_i\ \longleftarrow\
 \widetilde\alpha_i\in\mathbb H^2(B,\tau_{\le1} Rq_{i*}\mathbb Q)
              \longrightarrow\bar\alpha_i\in H^1(B,\mathcal L_i).
$$
确实，次数二在 $\tau_{\ge2}$ 的超上同调只看 $H^0(B,R^2q_{i*}\mathbb Q)$。对任一 $a\in A_i$，$\bar\alpha_i$ 在常值部分按 $a$ 读取的结果是
$$
                        q_{i*}(f_i^*v\smile a)\in H^1(B).               \tag{3}
$$
这是因为上文取迹箭头限制到 $\tau_{\le1}$ 后经由 $\mathcal L_i[-1]$，其在 $\tau_{\le0}$ 上为零。此处可全程用有理层计算，恢复霍奇权时推前降低次数二并降型 $(1,1)$。

若某个 (3) 非零，就已经造出一张代数对应给出的非零箭头
$$
                         V\longrightarrow H^1(B)\otimes A_i .           \tag{4}
$$
确切地，是将 $V\otimes A_i\to H^1(B)(-1)$ 以一次极化升起第二个输入。拉回、杯积、推前是代数对应，$A_i$ 的投影及逆极化都是一次上的有理霍奇映射，亦为代数。可分别限制到 $B$、$Y_i$ 的光滑完全交曲线，一次拉回单射。因此[主册第 123 份第 3 节](../123-K3行列式支撑的等号和Kuga-Satake对应.md)的 $r=1$ 给出指定 Kuga–Satake 对应的代数性。关于一次归约另见 [OpenAI 条件归约第 4 节](https://github.com/openai/math/blob/main/preprints/A-Conditional-Reduction-for-Algebraic-Kuga-Satake-Correspondences-September-10-2026/build/sections/generic.tex)。实际使用的表示论亦在下一份中核对。

## 三　若所有这些推前都为零，临界次数上只剩 Tate 像

假设 (3) 全都为零。则 $\bar\alpha_i$ 在 (2) 中只使用 $\mathcal K_i$。记
$$
             D=\bigotimes_{i=1}^m \tau_{\le1}Rq_{i*}\mathbb Q .
$$
按[导出杯积](https://stacks.math.columbia.edu/tag/0FKU)和到各侧的投影，$D$ 映到 $Rq_*\mathbb Q$。因系数为域，$D$ 的最高层次数至多 $m$，该层是 $\bigotimes_i\mathcal L_i$。若 $m>2b$，则 $\mathbb H^{2m}(B,D)=0$，给出开头的严格不等式情形。若 $m=2b$，则有规范同构
$$
 \mathbb H^{2m}(B,D)\simeq H^m(B,\bigotimes_i\mathcal L_i).
$$
因为去掉最高层后，超上同调最多到 $m-1+2b=2m-1$。此同构将各 $\widetilde\alpha_i$ 的乘积送到相应 $\bar\alpha_i$ 的乘积，至多差统一的位移符号。因此所有被测输入均经由 $H^m(B,\bigotimes_i\mathcal K_i)$。

这后一个群在 $H^{2m}(X)$ 中的像，包含于一般纤维给出的下列 Gysin 像中。
$$
          \left(\bigotimes_i W_i^\perp\right)(-b)
             \longrightarrow H^m(X_t)(-b)\longrightarrow H^{2m}(X).
                                                                         \tag{5}
$$
直接说明。$B\setminus U$ 实维至多 $2b-2$，所以 $U$ 上顶次紧支撑群满射到完整底上顶次群。$U$ 上局部系数的顶次紧支撑上同调就是余不变量，故又由 $t$ 旁小球内的顶次紧支撑类满射给出。在小球上每个族拓扑平凡，$D$ 的最高层进入相对乘积就是纤维上的外积。把它与小球的顶次紧支撑生成元相乘、再延拓到 $X$，正是纤维嵌入的 Thom 构造。这个论证只用小球上方光滑，故无需在边界上作 Gysin 假设。

最后取 $V,H$ 和各纤维一次结构的联合霍奇群。由下一份第一节，投到 $\mathfrak{so}(V)$ 的简单理想 $\mathfrak s$ 在各 $W_i^\perp$ 上均作用为零。于是 (5) 的像上 $\mathfrak s$ 作用平凡，这里将 $H^{2m}(X)$ 也加入联合群即可，或直接对 (5) 的像用霍奇商。整个 $V^{\otimes m}$ 由 $\mathfrak s$ 作用平凡的部分只能给出 Tate 像。因此 (1) 必为零，因为 $1\le m\le20$ 时 $\bigwedge^m V$ 无不变量。

同一论证还给出一个严格的加强。若至多**一个**槽的 (3) 非零，保留该槽的完整 $\mathcal L_i$。那么 (5) 的源作为 $\mathfrak s$ 表示除平凡项外至多出现旋量，后者权为半整数，不可能由 $V^{\otimes m}$ 映到。故 (1) 仍为零。这就证明若在临界处观察到非零，至少两侧各有一份真正非零的推前 (3)，而非仅有抽象的一次因子。

为避免路径歧义，(5) 内的 $W_i^\perp$ 按已换底的光滑纤维读取。(1) 要求在光滑射影模型上非零，仅在某一开集形式上写下非零的微分并不够。
