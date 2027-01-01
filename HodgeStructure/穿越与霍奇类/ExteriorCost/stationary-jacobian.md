# 将带框架扭层的奇性精确移到普通超曲面的奇点子概形

工作手证，接 [支撑曲线检验](./stationary-support.md)。本页使用的参数空间完全不要求曲线先分歧，适用于任意维 $n\ge4$。

设 $X$ 光滑连通复射影，$f:I\to K$ 为等秩丛箭头。$D=(\det f=0)$ 是整丰沛除子，且 $f$ 与每一秩层均横截。亦即在秩亏 $c$ 点，消去可逆子式，余矩阵 $x=(x_{ij})_{c\times c}$ 的 $c^2$ 个条目有独立微分。秩亏为零不加条件。记
$$
         Q=\operatorname{coker} f,\qquad
         Z=\operatorname{Sing}(D),\qquad L=\mathcal O_X(D).
$$
$Z$ 取除子方程及全部导数定义的概形结构。令 $\mathcal J$ 是 $|L|$ 中相对奇点子概形按 $Z$ 的 Hilbert 多项式取的平坦分层，使用关于任一固定极化的 Hilbert 多项式。即使在非约化底上也用该分层的概形结构。维数四时它在 $D$ 附近正是有 $\#Z$ 个普通二重点的参数层。

取充分大 $a$，$N=h^0(Q(a))$。取 $Q$ 的一份生成框架作 Quot 概形上的点 $q$，只留仍由 $H^0$ 的基给出的开部。以第零 Fitting 理想取支撑除子，限制到支撑属于 $|L|$ 的原像 $\mathcal U$。近 $q$ 此定义是态射，因为平坦形变仍有局部等秩丛表示，行列式定义相对 Cartier 除子，且这一步与任意换底相容。

**工作定理。** 支撑映射在 $q$ 附近经 $\mathcal J$ 分解，且
$$
                 \mathcal U\longrightarrow\mathcal J
           \quad\text{在 }q\text{ 光滑，相对维 }
                    N^2-1+h^1(X,\mathcal O_X).                       \tag{1}
$$
特别二者的约化在对应点有相同的半正规化切向核维数。这里所说的核是从半正规化到原约化的切映射之核。

## 一　局部行列式与奇点子概形平坦性

任意局部 Artin 形变 $Q_A$ 都仍有一份局部 $c\times c$ 方阵表示。可提原来的 $c$ 个生成元，核平坦且模极大理想为自由秩 $c$，故核仍自由。因微分独立，矩阵条目仍可作为相对 étale 坐标的一部分。支撑就是它的行列式，奇点子概形由所有 $c-1$ 阶子式给出，故对参数平坦。此论证对邻域内普遍层同样成立，或用平坦分层的泛性质在所有 Artin 截断上判定局部分解。

反过来取小扩张 $A'\twoheadrightarrow A$，核 $\varepsilon\mathbb C$ 被极大理想所杀。给定 $\mathcal J$ 上支撑形变 $D_{A'}$，以及模 $\varepsilon$ 后支撑在 $D_A$ 上的 $Q_A$。在秩亏 $c\ge2$ 点用刚才给出的 $Q_A$ 方阵，任取各条目的提升，仍记作 $x$。经单位校正后 $D_{A'}$ 方程为
$$
                F=\det x+\varepsilon g .
$$
记中心纤维的 $(c-1)$ 阶子式理想为 $J$。对任一无迹复 $c$ 阶矩阵 $B$，写 $\delta_B$ 是沿 $x\mapsto Bx$ 微分的导子，$E$ 为 $x$ 坐标的 Euler 导子，其余坐标取定。于是
$$
                 \delta_B g\in J,\qquad (E-c)g\in J .               \tag{2}
$$
因为 $\delta_B F$ 与 $(E-c)F$ 都属于 $F$ 的相对奇点理想，且分别等于 $\varepsilon\delta_Bg$ 和 $\varepsilon(E-c)g$。奇点子概形的平坦性允许在约化到中心前除这枚 $\varepsilon$。

由 (2) 得 $g\in J$。可在完成局部环检验。将幂级数按 $x$ 次数分解，因 $J$ 齐次，只余 $c$ 次部分。每个其余坐标的系数都是一个模 $J$ 的齐次多项式，被全体 $\mathfrak{sl}_c$ 杀掉。对其任意提升在 $\mathrm{SU}(c)$ 上作紧群平均，得到代表同一模类的 $\mathrm{SL}_c$ 不变量。齐次 $c$ 次的这类不变量只有行列式的倍数，在可逆矩阵上按行列式分轨道即可看到，所以也在 $J$ 内。由完成忠实平坦得局部环结论。

取 $g$ 对各余子式的表达并把相应的 $\varepsilon$ 修正加进 $x$，行列式恰等于 $F$。其余核平坦且提升指定 $Q_A$。$c=1$ 可直接取 $F$，在支撑外取零层。故这种提升在 Zariski 局部始终存在。

## 二　全局唯一可能的障碍

$D$ 是 Cohen–Macaulay，其奇点子集在 $D$ 上余维至少三。$Q$ 在 $D$ 上秩一极大 Cohen–Macaulay，光滑开部为线丛。在仿射交叠上，任意两份局部提升模 $\varepsilon$ 后已给定的同构必能提升。确实，删去中心奇点集后，两份线丛同构的障碍在
$H^1(D_{\rm reg}\cap U,\mathcal O_D)$，因深度至少三与 $D\cap U$ 仿射，该群为零。再由同样的深度延拓，此处可按 Artin 底的过滤逐层取局部上同调。自同态层亦由光滑部推回，等于除子的结构层。

在三重交叠上，所选同构的复合因而是 $1+\varepsilon\eta_{\alpha\beta\gamma}$，给出
$$
       \eta\in H^2(D,\mathcal O_D)
                      \simeq H^2(X,\mathcal O_X).
$$
最后同构用丰沛性及 $n\ge4$ 在 $\mathcal O_X(-D)$ 上的二、三次 Kodaira 消失。右边对应元记为 $\xi$。消去 $\eta$ 即可修正交叠同构并粘成所需层。

将这些提升先看成固定环境 $X_{A'}$ 上的层，暂时忘掉指定支撑。所得完美复形的障碍为
$$
     o(Q_A)=\pm\varepsilon(\xi\,\operatorname{id}_Q)
                          \in \varepsilon\operatorname{Ext}_X^2(Q,Q). \tag{3}
$$
说明 (3) 的相容性。平方零提升的局部障碍对象在每个开部是
$R\operatorname{Hom}(Q,Q)[2]\varepsilon$ 中的一点，其到零的路径给提升，见 [Pridham，Corollary 1.18、2.22](https://www.cambridge.org/core/journals/forum-of-mathematics-sigma/article/semiregularity-as-a-consequence-of-goodwillies-theorem/55DF5CE99F505568873324358305F82D)。对仿射覆盖作下降。已选各片提升和交叠同构后，Čech 次零及一次的差被平凡化，剩余障碍在三重交叠恰由提升的恒等模 $\varepsilon$ 自同构给出。该群按 $1+\varepsilon a\mapsto a$ 识别到 $\mathcal E nd(Q)$。更高相容没有负 Ext，因为 $Q$ 是层。故所得类正是三重差经自然箭头
$H^2(\mathcal E nd(Q))\to\operatorname{Ext}^2_X(Q,Q)$ 的像，给出 (3)。此处未假定一般障碍都在这个像内，关键是前两级已经选好。

由同文 Corollary 2.25 和 Remarks 2.23、2.27 的半正则性结论，对固定光滑射影环境与任意上述小扩张，有
$$
       0=\operatorname{tr}\big(\operatorname{At}(Q)\,o(Q_A)\big)
        =\pm\varepsilon\, c_1(Q)\smile \xi
        =\pm\varepsilon\, [D]\smile \xi
                 \quad\text{于 }\varepsilon H^3(X,\Omega_X^1) .
$$
这里用原文 $p=2$，因环境不动，拓扑陈类的水平提升仍在 $F^2$，且 Hodge 到 de Rham 退化保证所用的单射。单位上的一次 Atiyah 迹是第一陈类，最后等号也直接来自二项消解。硬 Lefschetz 对二次上同调给乘 $[D]$ 的单射，故 $\xi=0$。于是指定支撑上的全局提升确实存在。

## 三　支撑态射及切向

高扭生成框架可任意提升，由高次消失及 Nakayama 引理即可。因此支撑映射满足小扩张的形式光滑性。所有参数空间均局部有限型，给出 (1) 的光滑性。固定支撑时，层的一阶形变的局部比较仍由第二节给出，故等价类恰由
$$
             H^1(D,\mathcal O_D)\simeq H^1(X,\mathcal O_X)
$$
参数化。各类均可用一阶线丛扭转取得。换框维数为 $N^2-1$，因为 $Q$ 全局自同态仅为标量。这证明相对维数公式。

光滑换底与约化及半正规化相容。后者可由半正规性在光滑换底下保持、有限泛同胚在换底下保持以及该有限箭头在稠密开部为同构得到。故在两份半正规化切映射的交换方块中，上层是下层的直接换底，切向核同构。

注意这里是支撑落在固定 $|L|$ 的框架空间。若只用有限多条沿 $\mathbf P^1$ 给出的族且带尖点处一阶平凡化，只要这些族的行列式在原点附近总来自同一个线性系，完全可以将参数空间缩到这份框架空间再取射影闭包。

最后，平坦分层在 $D$ 的切空间也有简明公式
$$
                 T_D\mathcal J=H^0(X,\mathcal I_Z L)/\mathbb C f_D ,
                          \qquad f_D=\det f.                         \tag{4}
$$
由第一节局部计算，任一一阶形变的方程修正必在奇点理想，反之每个这样的修正都能由局部坐标修正得到，因而奇点子概形平坦。这即是 (4)。
