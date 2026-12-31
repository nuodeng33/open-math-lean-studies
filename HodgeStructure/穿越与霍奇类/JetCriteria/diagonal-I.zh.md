# 双邻域中的对角读数 I　四维情形的相对复形与共同变形

本页复核分裂切向构造的符号和相容性。特别要区别**带系数的相干层 Gysin 映射**和 Betti 循环类。本组均为手证。

设 $X$ 是光滑射影四维簇，$W$ 是光滑闭曲面，$N=N_{W/X}$。暂设 $X,W$ 以及以下切丛分裂在 $\overline{\mathbb Q}$ 上有定义
$$
                 T_X|_W=T_W\oplus N .
$$
给 $\beta\in H^0(W,K_W\otimes\det N)$，按切向投影对偶楔入，视为 $\Omega_X^2|_W\otimes\det N$ 的截面。截面自身允许任何复系数。取很丰沛 $L$ 和充分大的 $d$。

设 $U$ 为光滑仿射参数簇，$P=X\times U$，$B\subset P$ 为光滑截面族，$C=B\cap(W\times U)$ 对底光滑且横截。要求沿整个 $C$，局部方程 $f$ 的绝对微分为切向 $d_{W/\mathbb C}(f|_W)$ 的像，既没有法向项也没有底域或参数微分项。可在代数数定义的局部标架中检验，因为在 $C$ 上乘单位只令 $df$ 乘同一单位。

**结论。** 存在一份共同的相对类
$$
 z\in K_0(2B,B)_{\mathbb Q},\qquad
 j_{B_t}(z_t)=G_{W/X}(\beta)\in H^2(X,\Omega_X^2)
                                                \quad(t\in U).            \tag{1}
$$
这里先遗忘到 $K_0(2B)$，$G$ 为带系数的相干层推前。可在整群中选取代表。以下证明甚至对 $U$ 为一点也不需任何参数的一般性。

## 一　一个无需逐项挑代表的低次三角

写 $I=\mathcal O_P(-B)$。按 JetCriteria/01 的绝对负循环比较，$F^2\widehat{\mathrm{dR}}_{(2B,B)/\mathbb Q}$ 的相对纤维由下列二项复形右移一次计算
$$
              C^\bullet=\big[I^2/I^4\longrightarrow
                        (I/I^2)\Omega_{P/\mathbb Q}^1\big].
$$
未移位写在次数 $0,1$。局部 $d(f^2g)\equiv 2fg\,df\pmod {I^2}$。因 $B$ 光滑，$df$ 在 $B$ 上给余法线子丛，故其核层为 $\mathcal O_B(-3B)$，余核层为 $\Omega^1_{B/\mathbb Q}(-B)$。取典范截断得
$$
 \mathcal O_B(-3B)\longrightarrow C^\bullet
       \longrightarrow \Omega^1_{B/\mathbb Q}(-B)[-1].
$$
因为 $U$ 仿射且 $B/U$ 的相对维数为三，$H^4(B,\mathcal O_B(-3B))=0$。故
$$
    H^4(F^2\widehat{\mathrm{dR}}_{(2B,B)/\mathbb Q})
         =\mathbb H^3(C^\bullet)\twoheadrightarrow
                         H^2(B,\Omega^1_{B/\mathbb Q}(-B)).               \tag{2}
$$
这里不必先给 $\eta$ 的高阶修正选择，也无须为任何单个 $\eta$ 另证其绝对外微分的高阶条件。

## 二　遗忘以后读到的就是楔乘

在 $P$ 上沿 $B$ 完成。约化的 $F^2$ 条件是函数消失二阶、一次形式消失一阶。二倍层的条件则为四阶及二阶。两者之商恰为 $C^\bullet$。故相对类到二倍层的箭头是这份短正合列的连接。将后者投到普通二次形式并把系数限到 $B$，所得复合由
$$
              (I/I^2)\Omega^1_{P/\mathbb Q}\longrightarrow
                          \Omega^2_{P/\mathbb Q}|_B,\qquad
                              f\omega\longmapsto df\wedge\omega           \tag{3}
$$
给出，零次项给零。确实，任意一次项提升的外微分模 $I$ 如此，若改动提升，差含 $I^2$，微分模 $I$ 仍零。二次及以上的提升项可直接取零。按 Čech 次数 $i$、总微分 $\partial+(-1)^i d$，这里产生二次形式的项在 $i=2$，符号为正。不同锥的惯例至多使整个连接反号。因 $df\wedge df=0$，(3) 经过 (2) 的右端。若先直接取 $u$ 在 (2) 下的一份原像，系数为一。若先指定 $0\to\mathcal O_B(-2B)\xrightarrow{df}\Omega^1_{P/\mathbb Q}|_B(-B)\to\Omega^1_{B/\mathbb Q}(-B)\to0$ 的连接 $\eta=\partial u$ 且将它原样作为零次分量，则二项复形中 $2df$ 的规范相应给出两倍 $u$，不可把两种取法的系数混写。

将相对负循环的此片之外都置零。光滑环境内的 Cartier 计算先在仿射上用有限截断，再按覆盖下降。绝对负循环的相对陈特征与相对 $K$ 论同构，可用 [CHSW 的 $K^{\rm inf}$ 幂零不变性](https://arxiv.org/pdf/math/0502255#page=14)，亦见 [Cortiñas–Weibel](https://arxiv.org/pdf/0807.1811#page=17)。这给一份实际相对类。其投到普通 $K_0(2B)$ 后再作陈特征读数即 (3) 再降到复数底。这里用负循环到 Hochschild 的自然投影及普通外幂，按通常阶乘归一化；光滑情形回到普通陈特征。在次数二上，双层的关系 $2f\,df$ 限系数到 $B$ 为零，故没有额外的商。以上都是箭头的计算，不要求在某一链模型上自然选定完整丛。

## 三　实际取出的 $u$

对光滑余维二嵌入 $i:C\to B$，所用相干层 Gysin 是
$$
 H^v(C,F|_C\otimes\det N_{C/B})\longrightarrow H^{v+2}(B,F).
$$
由正则嵌入的 Koszul 解消有 $i^!F=F|_C\otimes\det N_{C/B}[-2]$，取余单位即此映射。局部用两份方程 $x_1,x_2$ 及相应法向行列式基时，是先取广义分式 $a/(x_1x_2)$ 再忘记支撑。它与局部自由系数的短正合列相容，并与横截换底相容。余维是偶数，跨过一次连接不引入交换负号。需要无穷维底方向时，用同一有限 Koszul 复形即可。

此处 $N_{C/B}=N|_C$。由伴随公式，$\beta|_C$ 可读为
$$
 \Omega^1_{C/U}(-B)\otimes\det N|_C
                  \longrightarrow \Omega^1_{B/\mathbb Q}|_C(-B)
                                             \otimes\det N|_C
$$
左侧的一份截面。这里的层映射由切向分裂经 $df$ 取模给出，关键是 $df$ 沿 $C$ 没有被漏掉的绝对底分量。沿 $C\to B$ 作 Gysin 得 (2) 右侧的 $u$。对 $u$ 作 (3) 时，按伴随公式在 $C$ 上恢复的恰为原切向顶形式。取单纤维、降到复数底，再用相干层 Gysin 的横截换底，得到 $G_{W/X}(\beta)$ 的系数限制。第 1243 份的高次同构最后给 (1)。

## 四　这些一阶条件确有大族

若 $L$ 也在代数数上定义，先在 $W$ 上取代数数定义的光滑 $d$ 次除子。切向分裂给第一无穷小邻域到 $W$ 的代数 retraction，可由光滑局部提升的差为导子直接看出。对于线丛，还需该 retraction 下 $L^d|_{2W}$ 可与其在 $W$ 上的拉回相同，**不能**只从切向分裂自动断言这一点。在下一页的对角情形，交换对合的奇偶分解给这份线丛相容性。或者只须事先给一份绝对微分符合假设的光滑截面。

一旦固定这样的 $f_0$，使 $f=f_0+g$ 且 $g\in H^0(X,\mathcal I_W^2 L^d)$。$g$ 的绝对及参数微分在 $W$ 上都为零。离开 $W$ 是无基点的仿射变动方向，沿 $W$ 已保证在 $C$ 上光滑。故一般成员光滑。可在参数光滑开部取稠密主仿射开部，共同应用 (1)。此仿射系的射影闭包余维为
$$
                   h^0(2W,L^d|_{2W})-1=O(d^2).
$$
若把 $W$、一阶数据或复数系数的场扩大，都须保留沿 $C$ 的绝对余法线条件。不能将有复数底分裂自动替换为绝对分裂。
