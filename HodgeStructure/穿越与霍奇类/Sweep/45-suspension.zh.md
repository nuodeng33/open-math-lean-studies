# 从任意低维光滑超曲面抬升，算清实际霍奇轨迹余维的门槛

本页回应主线第 1152 份所用实际余维条件。令 $C=(f=0)\subset\mathbb P^{2r+1}$ 为任意光滑复超曲面，次数 $a\ge3$。取 $n>r\ge1$，$m=n-r$，$e\ge1$，$D=ae$。不假定 $C$ 的有理霍奇猜想。

**工作定理。** 每份本原有理霍奇类 $\alpha\in H^{2r}(C)$ 均可通过实际代数对应抬为某光滑 $D$ 次超曲面 $X^{2n}\subset\mathbb P^{2n+1}$ 上的本原有理霍奇类 $\lambda$。有另一实际代数对应把 $\lambda$ 送回
$$
                        e^{\,2r+1}(1-D)^m\,\alpha .               \tag{1}
$$
所以两者的代数性等价。并且 $\lambda$ 的实际霍奇轨迹有一条分支，余维至多
$$
           \binom{D+n+r+1}{n+r+1}
            -(2r+2)\binom{e+n+r+1}{n+r+1}.                       \tag{2}
$$
这是对原点本身的实际分支，没有把切空间当成分支。

## 1　构造光滑成员

固定余维 $m$ 的线性空间 $W=\mathbb P^{n+r+1}\subset\mathbb P^{2n+1}$，其方程为 $u_1=\cdots=u_m=0$。在 $W$ 上取 $2r+2$ 枚一般的 $e$ 次式 $G=(G_0,\ldots,G_{2r+1})$。它们的零集 $T$ 为维数 $m-1$ 的光滑完全交。令
$$
               B=(f(G)=0)\subset W,\qquad
               F=\widetilde{f(G)}+\sum_{j=1}^m u_j A_j ,
$$
其中波浪号表示任意线性选定的次数 $D$ 延拓，$A_j$ 为 $D-1$ 次式。一般 $G$ 使 $B$ 在 $W\setminus T$ 光滑。确实固定该处一点，$G$ 的值和一阶导数可任意指定，$f$ 在其非零零点梯度非零，故发生奇异的关联维数少于参数维数。

沿 $T$，$f(G)$ 在 $W$ 上至少消失至 $a$ 阶。可选 $m$ 枚横向导数在 $T$ 上无公共零点，因为 $\dim T=m-1$ 且扭转无基点。一般 $F$ 因而沿 $B$ 光滑，在 $W$ 外使用 Bertini，得到所需 $X=(F=0)$。这里 $B$ 整体可以有很大的奇异集，原 $X$ 却光滑。

## 2　解消和对应

沿 $T$ 爆破整个射影空间，记爆破后的环境为 $\widetilde Y$，严格变换为 $\widetilde W,\widetilde B,\widetilde X$，例外除子为 $E$，超平面拉回为 $H$。$\widetilde W$ 是有理映射 $G$ 的图闭包，得态射 $g:\widetilde W\to\mathbb P^{2r+1}$，且
$$
                   g^*h=eH-E .
$$
沿 $T$，各个 $G_i$ 给出法向坐标，故 $\widetilde W$ 的例外除子是 $T\times\mathbb P^{2r+1}$，$g$ 在其上是第二投影。$\widetilde B=g^{-1}(C)$ 光滑且与该除子横截。在除子外用第 1 节，在除子上用 $C$ 的光滑性。记
$$
 q=g|_{\widetilde B}:\widetilde B\to C,\qquad
 j:\widetilde B\hookrightarrow\widetilde X,\qquad
 \rho:\widetilde X\to X.
$$
$\widetilde B$ 的维数 $n+r$，所以
$$
           \Phi=\rho_*j_*q^*,\qquad
           \Psi=q_*j^*\rho^*
$$
分别把中次类送到 $X$ 和送回 $C$。全部算子由代数图、转置图及复合给出。

## 3　例外部分不丢失原始类

设 $c:C\hookrightarrow\mathbb P^{2r+1}$。本原性给 $c_*\alpha=0$，因为目标空间是一维，配上 $h^r$ 即得零。$\widetilde B$ 是 $g$ 对 $C$ 的横截原像，故 $q^*\alpha$ 推到 $\widetilde W$ 等于 $g^*c_*\alpha=0$。特别与 $H^n$ 配对为零，所以 $\Phi(\alpha)$ 在 $X$ 上仍是本原类。

也有
$$
                        \rho^*\Phi(\alpha)=j_*q^*\alpha .          \tag{3}
$$
确实，$\widetilde X$ 是光滑 $X$ 沿光滑 $T$ 的爆破，其例外除子为 $\mathbb P(N_{T/X})$。$\widetilde B$ 与它横截相交于 $T\times C$，该交集到例外除子的嵌入经过
$$
       T\times C\ \longrightarrow\ T\times\mathbb P^{2r+1}
         =\mathbb P(N_{T/W})\ \longrightarrow\ \mathbb P(N_{T/X}).
$$
最后一个映射来自 $N_{T/W}\subseteq N_{T/X}$，因为 $F|_W$ 沿 $T$ 至少二阶消失。由横截基变换，$j_*q^*\alpha$ 限制到例外除子等于从 $T\times C$ 推前第二因子上的 $\alpha$。它在所列第一箭头后已经为零。故 $j_*q^*\alpha$ 与所有例外支撑类正交。爆破上同调分解和投影公式给出 (3)。这里没有假定 $T$ 的全部上同调代数。

## 4　回读的非零系数

$\widetilde W$ 在 $\widetilde Y$ 由 $m$ 个 $H-E$ 型方程完全切出，$\widetilde B$ 在其中是 $a(eH-E)$ 型除子。$\widetilde X$ 在 $\widetilde Y$ 中为 $DH-E$ 型除子，因 $X$ 在 $T$ 处光滑，重数恰为一。由法丛列
$$
      c(N_{\widetilde B/\widetilde X})
              =\frac{(1+H-E)^m(1+a(eH-E))}{1+DH-E}.
$$
为了求 $q_*c_m$ 只要计算在一般纤维上的积分。该纤维有 $eH-E=0$，且 $H^m$ 的积分为 $e^{2r+1}$。后者可由图闭包计算。一般给定目标标号时，指定 $G$ 的比例给 $W$ 中 $2r+1$ 个 $e$ 次方程；也可用
$$
     \int_{\widetilde B} H^m q^*h^{2r}
        =a\int_{\widetilde W}H^m(eH-E)^{2r+1}
        =a e^{2r+1},
$$
因为 $\operatorname{codim}_W T=2r+2$，该展开中所有含 $E$ 的项推回 $W$ 均为零。故
$$
 q_*c_m(N_{\widetilde B/\widetilde X})
    =e^{2r+1}[z^m]\frac{(1+(1-e)z)^m}{1+(D-e)z}
    =e^{2r+1}(1-D)^m .
$$
由 (3) 及自交公式，$\Psi\Phi(\alpha)=q_* (q^*\alpha\,c_m)$，即得 (1)。因此 $\lambda=\Phi(\alpha)$ 的代数性等价于 $\alpha$ 的代数性。

## 5　实际分支维数

允许 $G$ 在上述光滑开部变化，允许 $F$ 为 $f(G)$ 的所有延拓。各爆破、光滑模型及图在收缩到参数开部后组成光滑射影族。固定 $C$ 上的 $\alpha$ 借相对图对应送到各纤维，给出平坦的有理霍奇类。令 $N_0=n+r+1$。参数映射
$$
     G\longmapsto f(G)\in H^0(W,\mathcal O_W(D))
$$
的微分在一般 $G$ 处单射。若 $\sum_i(\partial_i f)(G)V_i=0$，$V_i$ 均为 $e$ 次式，则所有 $V_i=0$。因为各 $\partial_i f(G)$ 的公共零集正是 $T$，它们在多项式环中是长 $2r+2$ 的正则序列，首个 Koszul 关系的系数次数为 $(a-1)e>e$。于是微分秩为 $(2r+2)\binom{e+N_0}{N_0}$。这也说明映射在复解析局部可以选为浸入。

余下沿 $W$ 消失的方程参数全都自由，故在全部次数 $D$ 方程中得到 (2) 的实际余维。映射像局部取锥，因任意非零标量有 $a$ 次根，射影化不改变余维。于是给定抬升类的霍奇轨迹有一条真正分支满足 (2)。

## 6　对余维路线的约束

取 $r=2$。对任何固定 $n\ge3$，如果能证明在所有充分大 $D$ 的 $2n$ 维射影超曲面上，只要实际霍奇轨迹余维满足
$$
             \operatorname{codim}\le (1-o(1))\,D^{n+3}/(n+3)!
$$
就一定代数，则该定理已经蕴含**所有次数的光滑射影四维超曲面上的有理霍奇猜想**。因为对任意固定 $a\ge3$，式 (2) 的首项归一化系数为
$$
                       1-\frac6{a^{\,n+3}}<1 ,
$$
故沿 $D=ae\to\infty$ 终会进入上述范围，由 (1) 回读。一次和二次超曲面中次本来代数，其余余维亦由 Lefschetz 处理。同理对任意固定 $r$，把 $n+3$ 改为 $n+r+1$，归一化系数为 $1-(2r+2)/a^{n+r+1}$。

这说明在主线第 1152 份的 $c_2D^{n+3}$ 范围内，只把固定小常数改进到用上述归一化趋近一，就已经能统一带回任意次数的四维超曲面。若能提高幂次甚至只额外乘随 $D$ 发散的因子，也足够。它没有证明当前固定小常数已经达到这一门槛，也没有把任意光滑射影簇直接约化为射影超曲面。
