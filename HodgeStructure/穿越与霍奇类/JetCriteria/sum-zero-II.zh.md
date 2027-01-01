# 阿尔巴内塞求和纤维（二）用同一对实际对应分裂除零次一次外的整个 Chow 动机

**工作手证，待复核。** 沿 [I](./sum-zero-I.zh.md)，用有理系数的反变 Chow 动机，记余维 $\dim X$ 的对应 $X\rightsquigarrow Y$ 为从 $h(X)$ 到 $h(Y)$。设 $P$ 为 $X$ 上去掉零次和一次的投影，具体在第二节选取。则
$$
                  \boxed{\, (X,P)\text{ 为 }h(Y')\text{ 的直和因子}.\,} \tag{1}
$$
换言之有同一对实际有理对应 $R',T'$ 使 $T'R'=P$ 在**有理 Chow 群**已成立。因而二次及更高次的全部上同调都能同时保留，且将这对对应与任一光滑射影簇的对角相乘仍使该分裂成立。对有理霍奇类、代数循环及几何余级，可用同一对箭头取回。

## 一　商的两次取图不丢对应

沿 [sum-zero](../ExteriorCost/sum-zero.md) 的记号。$F$ 为求和纤维，取商解消图
$$
              F\xleftarrow{u} Z\xrightarrow{v}Y,\qquad
              F\longrightarrow W=F/\mathfrak S_r\longleftarrow Y .
$$
其中 $u$ 为双有理，$v$ 泛有限总次数 $c=r!$。$p_i:F\to X$ 为各位置的投影。取
$$
               R=c^{-1}v_*u^*\sum_i p_i^*,\qquad
               T_0=u_*v^* .
$$

在有理 Chow 对应中即有
$$
    u_*v^*v_*u^*=\sum_{\delta\in\mathfrak S_r}\Gamma_\delta,
                      \qquad T_0R=\sum_i p_i^* .                  \tag{2}
$$
确实在 $Z\times Z$ 对 $Y$ 的对角作精细拉回，得到支撑在 $Z\times_Y Z$ 上的 $\dim F$ 维循环，再沿 $u\times u$ 真推。其像支撑在 $F\times_W F$。此处要在**带支撑的 Chow 群**中计算，因为用到在稠密开部的限制是否唯一。$F$ 到 $W$ 有限，故这个支撑的全维分量只能是各置换图，剩余低维部分对这种维数的群无贡献。在一份共同开部是有限平展商的通常图复合，每份重数一。定位给出首式，次式由求和不变性即得。

取 $B\subset X$ 为光滑连通很丰沛完全交曲线，$x_*\in B$ 固定。令 $i:B\hookrightarrow X$。在 $F$ 切入位置
$$
             X\times B^q\times\{x_*\}^{r-q-1}.
$$
如 sum-zero 第四节，取支配 $X$ 的各分量的光滑射影解消之并 $Z_0$，记 $h:Z_0\to F$，$l=p_1h:Z_0\to X$，其总次数 $d_B>0$。对 $q=0$ 用空积与 $d_B=1$。点 $b$ 事先取一般，保证这份换底在泛点平展。投往后面各槽时，因都经过 $B$，记 $p_j h=i b_j$。

令 $T=d_B^{-1}l_*h^*T_0$。由 (2) 及泛有限态射的投影公式，得
$$
             TR=1+M i^*,\qquad
             M=d_B^{-1}\sum_{j=2}^r l_* b_j^*:h(B)\to h(X).
                                                                    \tag{3}
$$

## 二　去掉零次和一次

写
$$
   h(B)=\mathbf 1\oplus h^1(B)\oplus\mathbb L,\qquad
   \mathbb L=\mathbf 1(-1).
$$
用 $x_*$ 作曲线分解的基点。记各项投影为 $\pi_i^B$，$i=0,1,2$。取 $X$ 的零次投影为 $\pi_0^X=[x_*]\times X$，则 $i^*\pi_0^X=\pi_0^B i^*$。令 $a=\pi_1^B i^*$，视为 $h(X)\to h^1(B)$。按弱 Lefschetz，$a$ 在一次有理上同调上单射。利用极化取一次群上的有理霍奇左逆。它由 $B\times X$ 上的一枚有理除子给出，因为按曲线对偶，相应的 $H^1(B)\otimes H^1(X)$ 张量有型 $(1,1)$。用 Lefschetz $(1,1)$ 定理即可。以 $\pi_1^B$ 和 $1-\pi_0^X$ 作输入、输出投影，得到
$$
                           s_0:h^1(B)\to h(X).
$$
令 $b=a s_0$。在 $H^1(B)$ 上 $b^2=b$，且 $\operatorname{im} b$ 为 $H^1(X)$ 的像。故在 **$h^1(B)$ 的自同态**中也有 $b^2=b$。事实上 $B\times B$ 上同调平凡的有理除子在 $\operatorname{Pic}^0(B\times B)_\mathbb Q$ 中，因而为两份单边拉回的和。在输入输出两端都用 $\pi_1^B$ 后这些项全部消失。所以曲线一次动机自同态在上同调上忠实。这里不对 $X\times B$ 上的余维 $n$ 循环使用此忠实性。

置 $s=s_0 b$。则 $as=b,\ sb=s$，从而 $sas=s$。故 $\pi_1^X=sa$ 是一枚投影。它在一次上为恒等，其它上同调均为零。并且 $\pi_0^X s=0$，$a\pi_0^X=0$，故与零次投影正交。令
$$
                     P=1-\pi_0^X-\pi_1^X .
$$
有 $\pi_0^Bi^*P=0$，$baP=b(a-ba)=0$，故 $i^*P$ 通过直和因子
$$
                 V=(1-b)h^1(B)\oplus \mathbb L
$$
分解。必须保留 $(1-b)h^1(B)$ 这一项。它在上同调上收不到输入，不能据此说它在作为 Chow 对应的 $i^*P$ 中也消失。

## 三　在曲线的两个位置作三角反演

在 $(X,P)$ 上用 (3) 得
$$
                   P T R P=P+vu,\qquad
           u=i^*P:(X,P)\to V,\quad v=PM|_V .
$$
沿 $V$ 的上述两项顺序，$uv$ 是形如
$$
                      \begin{pmatrix}0&c\\0&\lambda\end{pmatrix}
$$
的矩阵。左上角在上同调中为零，因为 $P$ 消去一次。按前节曲线上的忠实性，它已是零对应。左下角因 $\operatorname{Hom}(h^1(B),\mathbb L)=0$ 而消失，该群在取一次投影前就只来自余维零循环。

右下角属于 $\operatorname{End}(\mathbb L)=\mathbb Q$，同样在上同调即可求出。$P$ 在二次上是恒等，令 $\epsilon:\mathbb L\to h(B)$ 为顶次因子的嵌入，由点 $x_*$ 给出，则
$$
                        \lambda=\int_B i^*[M\epsilon]\ge0 .
$$
理由是 $M\epsilon$ 的数值除子类为
$$
                   d_B^{-1}\sum_{j=2}^r l_* b_j^*[x_*].
$$
在每个常值分量，拉回点线丛的第一陈类为零；在非常值分量，拉回为有效除子。真推后仍有效或零，与完全交曲线的数值交非负。因此 $1_V+uv$ 是可逆上三角矩阵。直接相乘即得
$$
              \big(P-v(1_V+uv)^{-1}u\big)(P+vu)=P .
$$
设 $\rho:Y'\to Y$ 为 I 所取有限平展覆盖，次数为 $b_0$。取
$$
        R'=\rho^* R P,\qquad
        T'=\big(P-v(1_V+uv)^{-1}u\big) P T
                                  \frac{\rho_*}{b_0}.
$$
由投影公式得 $T'R'=P$。这证明 (1)。

故一般有理霍奇猜想可只在单连通光滑射影簇上研究。对单张 $X$，这里的结论还保持一对实际对应、全部二次及更高次、与任意辅助簇的外乘相容。不能把这些分裂本身当作从一个尚未知代数的霍奇类产生循环。
