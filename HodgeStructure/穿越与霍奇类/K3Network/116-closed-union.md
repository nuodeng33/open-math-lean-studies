# 有幂零交的两个闭片，带号 K₀ 的拼合

本份的拼合在几何循环的总支撑上做。目的在于保留相对幂上已经造出的带号类。仅有闭片上两份虚类的限制相等，一般不能擅自当作两份向量丛有了粘接同构。

令底为本质有限型的局部复代数，族和投影同[第 115 份](./115-relative-chow.md)。允许对任意正整数 $m$ 在
$$
               X_A^m=X_A\times_A\cdots\times_A X_A
                 \qquad (X_A=S_A^{21})
$$
用 $E=e^{\boxtimes m}$。令 $r=21m$。群用有理系数，$K$ 用完美复形的非连通代数 $K$ 理论。下文 $\mathcal H(A)$ 代表 $E\,H(X_A^m)$，其中 $H$ 可取 $K,HH,HC,HN,HP$ 等，后三类循环同调和 Hochschild 同调均相对 $\mathbb Q$ 计算。

**拼合结论。** 令
$$
        A=A_1\times_D A_2,\qquad A_1\twoheadrightarrow D,
                                  \qquad A_2\twoheadrightarrow D,       \tag{1}
$$
对应于局部底是两闭片的概形论并，$D$ 为其概形论交。族从原光滑 K3 族一次拉回到此图。则

* 任意两枚 $\mathcal K_0(A_i)$ 的类只要在 $\mathcal K_0(D)$ 相等，就来自同一枚 $\mathcal K_0(A)$ 的类。
* 若 $\mathcal K_1(A_1)\oplus\mathcal K_1(A_2)\to\mathcal K_1(D)$ 的差满射，这一拼合唯一。
* 对任一幂零满射 $A\to A'$，$\mathcal K_0(A)\to\mathcal K_0(A')$ 是同构。

这里不假设 $A$ 或 $D$ 为 Artin 环。第一条也不要求底上已有完整的 Chow 分裂。

## 一　带号 Hochschild 同调无负次

对相对微分形式，$E R\Gamma(X_A^m,\Omega^p_{X_A^m/A})$ 仅在 $p=r$ 时有内容，此时是一枚秩一射影 $A$ 模 $L_A$ 放在上同调次数 $r$。这是光滑适当换底、Künneth 公式及带号投影留下的相对 Hodge 数给出的，也可在局部环上用最小完美复形看出。$L_A$ 从 K3 参数空间的一条固定线丛拉回，故对任意换底相容。

对绝对 Hochschild 同调用[导出 HKR 滤过](https://arxiv.org/pdf/1802.03261#page=14)，再用余切复形传递三角过滤各片。带号投影后第 $p$ 片只剩
$$
          L_A\otimes_A^{\mathbf L}
            \mathbf L\Lambda^{p-r}(\mathbb L_{A/\mathbb Q})[p-r],
                         \qquad p\ge r ,
$$
使用同调次数。余切复形及这些导出外幂都在同调非负次数。从仿射上的 HKR 滤过作有限仿射覆盖的下降即可使用这层计算。各片下界趋于正无穷，有限覆盖只带来有界的次数偏移。特别是
$$
        \mathcal{HH}_{<0}(A)=0,\qquad
        \mathcal{HH}_0(A)=L_A,\qquad
        \mathcal{HH}_1(A)= L_A\otimes_A\Omega^1_{A/\mathbb Q}.          \tag{2}
$$
最后一式只用到 $p=r+1$ 的第一个次数，$p=r$ 在正次数无群，更高片从次数二起。具体地，截断至 $r$ 以下全消失，完整第 $r$ 片只有次数零，故下降滤过的正合列给 $\mathcal{HH}_1\simeq\pi_1 F^{r+1}$，再模 $F^{r+2}$ 不变。

普通循环同调由 Connes 正合列，或同伦轨道的连通性，给
$$
   \mathcal{HC}_{<0}=0,\qquad \mathcal{HC}_0(A)=L_A,\qquad
   \mathcal{HH}_1(A)\twoheadrightarrow\mathcal{HC}_1(A).
$$
所以每一底环的满射都使 $\mathcal{HC}_0,\mathcal{HC}_1$ 满射。对一次只需用 Kähler 微分沿满射诱导满射，无需假定底光滑。

## 二　闭图的两阶误差为零

对 (1) 的任一谱值函子写
$$
     F_{\mathcal H}=
       \operatorname{fib}\left(\mathcal H(A)\longrightarrow
             \mathcal H(A_1)\times^h_{\mathcal H(D)}\mathcal H(A_2)\right).
$$
对幂零满射时改记普通同伦纤维。由 [Cortiñas、Haesemeyer、Schlichting、Weibel 的定理 4.2、4.5、4.6 与推论 3.13](https://arxiv.org/pdf/math/0502255#page=13)，无穷小 $K$ 理论与周期循环同调对上述两种图的 $F$ 都是零。确切地，无穷小 $K$ 理论是 $K\to HN$ 的纤维，闭图可用该文第 3.12 定理证明中的闭覆盖下降，亦可在族的仿射开部和各交叠上用环切除。族对底平坦，故 (1) 在这些仿射坐标环上仍给满射拉回方块。取全局下降与取有限群的有理幂等直和项均保持这些纤维。幂零情形用同文的幂零不变性。于是
$$
              \pi_j F_{\mathcal K}
                 =\pi_j F_{\mathcal{HN}}
                 =\pi_{j-1}F_{\mathcal{HC}} .
$$
最后一个移位用负、周期、普通循环同调的正合三角。

设 $T$ 为普通循环同调图中右侧的同伦拉回。由第一节，$\pi_{-1}T=0$，并且
$$
                 \pi_0T=L_{A_1}\times_{L_D} L_{A_2}=L_A.
$$
这里先用 $\mathcal{HC}_0(A_1)\twoheadrightarrow\mathcal{HC}_0(D)$ 除去负一次，再用 $\mathcal{HC}_1(A_1)\twoheadrightarrow\mathcal{HC}_1(D)$ 除去零次中的连接项。最后的等号由原线丛为局部自由及 (1) 得到，且来自自然箭头。因此
$$
                   \pi_{-2}F_{\mathcal{HC}}
                      =\pi_{-1}F_{\mathcal{HC}}=0.
$$
对幂零满射，直接由无负次和零次满射即有同一对消失。

## 三　回到代数类

第二节正给 $\pi_{-1}F_{\mathcal K}=\pi_0 F_{\mathcal K}=0$，故
$$
        \mathcal K_0(A)\ \simeq\
          \pi_0\big(\mathcal K(A_1)\times^h_{\mathcal K(D)}
                                          \mathcal K(A_2)\big).
$$
右边满射到两边零次群的普通纤维积，核是上文一次群差映射的余核。因此得到两条拼合结论。幂零情形直接得零次同构。

**范围。** 同样的证明对任意光滑射影族及相容的有限群有理投影成立，只须相对投影的微分形式上同调只留 $p=j=r$ 一格，且该格为换底相容的向量丛。这里连秩一也不需要。若试图去掉投影，负次循环同调可能重新出现，不能沿用本推导。
