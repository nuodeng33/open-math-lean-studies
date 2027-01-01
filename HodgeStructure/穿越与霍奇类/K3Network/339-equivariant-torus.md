# 将全部图层、乘积层与形变障碍搬到同一个线性环面上

从 317–338 继续。为了让更多类型的真实几何箭头进入二阶方程，本页把已用到的层和障碍放进一个更简单的等变范畴。这里保留**整张 Yoneda 平方**，包括非对角块与高层全局项。没有给出这张平方在一般切向的全部解。

## 一　采用对偶过的 McKay 等价

取 $B=A_0=E^2,\ A=E^g,\ X=S\times A$，$S=\operatorname{Km}(B)$。记 $G=\{1,\iota\}$，在 $B$ 上反演，在 $A$ 上平凡。继续写 $f:\widetilde B\to B,\ q:\widetilde B\to S$，必要时外乘 $A$ 的恒等。取
$$
       \Psi:D^b_G(B\times A)\longrightarrow D^b(X),\qquad
                \Psi(F)=(Rq_*Lf^* F)^G .
$$
这是等价。实际使用的输入为 [Bridgeland–King–Reid 定理 1.1](https://arxiv.org/pdf/math/9908027#page=4)，其方向是 $Rf_*q^*$。本例 $G$ 簇的轨道闭包分支为 $S\times A$，普遍族为 $\widetilde B\times A$。在固定点附近取反号两坐标 $x,y$，其余坐标不动。长度二、正负各一维的簇若 $x$ 在坐标代数中生成负线，则 $y=ax,\ x^2=b$，其余不变坐标固定为标量。另一图交换 $x,y$。这些族图给出上述商与普遍族，也对 Artin 系数有效，因可在局部自由的正负两线取 $1,x$ 为基。总簇投到粗商的自纤维积维数为 $g+2$，固定位置上由两枚射影线和 $g$ 个自由坐标组成，满足定理的维数条件。稳定子行列式为一。

对 $\mathcal D$ 取与各自结构层的导出对偶（不加移位），则 $\mathcal D_X\Psi\mathcal D_{B\times A}$ 是 $Rf_*q^*$ 的右伴随。中间记 $\mathcal D_{\widetilde B\times A}(-)=\mathbf R\mathcal Hom(-,\omega_{\widetilde B\times A})$，保留自然等变作用。由三者同维、两端典范丛平凡且不变，$f^!=\mathcal D_{\widetilde B\times A}Lf^*\mathcal D_{B\times A}$，再用 $q^*$ 的等变右伴随即可。因此 $\Psi$ 本身为等价。这里不用把 BKR 的右伴随误当成 $\Psi$ 本身。

## 二　两类支撑的逆像均为子环面平移

按 320 的约定取满秩 $R$，写
$$
 \Gamma(R,y)=\{(b,x):b=Rx-y\},\qquad
 \Pi(w,t;v,s)=\{(b,x):wb=t,\ vx=s\},\quad 2t=0 .
$$
令 $\mathrm{sgn}$ 表负角色。则
$$
  \Psi(\operatorname{Ind}_1^G\mathcal O_{\Gamma(R,y)})
              =P_{Z(R,y)},\qquad
  \Psi(\mathcal O_{\Pi(w,t;v,s)}\otimes\mathrm{sgn})
              =Q_{W(D_{w,t},v,s)} .
$$

第一式中图的两条方程在反拉后仍为正则列，因 $R$ 光滑满。取诱导的正部分等于只取原先一份，其推前正是 320 的闭嵌入。第二式只需看 $B$ 位置。椭圆曲线 $C=\{wb=t\}$ 全变换为 $F=F_{w,t}$ 加四条例外曲线 $e_\alpha$，结构层反拉无高次因仍为有效 Cartier 除子。限制到 $F$ 的核为四份 $\mathcal O_{e_\alpha}(-1)$，均有**正号**作用，因为在反演 $(u,v')\mapsto(-u,v')$ 的局部坐标里 $F$ 的方程 $v'=0$ 为正。故推到 $S$ 取负部分仅余 $F\to D$ 的二次覆盖的负线，按 Euler 特征其次数为 $-2$。

对任意平移偶翻层和它们的有限直和，实际 Ext 代数遂是普通环面上相应直和的 Ext 代数取 $G$ 不变量。因为在特征零取有限群不变量正合，次数与复合保持。特别需保留两张相反号的图及它们间的箭头，不能只把曲面局部当作环面的某一张开片。

## 三　形变方向也可准确搬运

以下暂不写 $A$，最后对它外乘对角。记 $\Delta$ 为 $B$ 的对角，$I$ 为反演图。恒等变换核在 $G\times G$ 下是
$$
          \mathcal K=\operatorname{Ind}^{G\times G}_{G_{\rm diag}}
                      \mathcal O_\Delta
          = \mathcal O_\Delta\oplus\mathcal O_I .
$$
因为按等变卷积，在两项中取输入侧群的不变量正是将原物和它的反演拉回通过标架识别。由诱导伴随，
$$
 \operatorname{Ext}^2_{G\times G}(\mathcal K,\mathcal K)=
       \operatorname{Ext}^2_B(\mathcal O_\Delta,\mathcal O_\Delta)^G
           \oplus \operatorname{Ext}^2_B(\mathcal O_\Delta,\mathcal O_I)^G .
$$
右侧下标 $B$ 表在 $B\times B$ 上的核。前者用 $(x,y)\mapsto(x,y-x)$ 及原点 Koszul 给
$$
            H^2(\mathcal O_B)\oplus H^1(T_B)
                         \oplus H^0(\bigwedge^2 T_B).
$$
后者因横截给十六个一维位置，每个在一枚二挠点上；$G_{\rm diag}$ 对两个法线方向的行列式为一，故全取到。卷积时，这十六项先将对象送至其反演拉回移位二，再用所选的等变标架回到对象。给对象的标架乘上负角色，十六项同时反号，前三项不改。这也可由核的两直和项直接算，限制输入为正不变量后只需看从 $\mathcal O_\Delta$ 出发的两个分量。

沿 $\Psi$ 搬运核自扩张是同构。确实 $\Psi$ 及伴随都由等变核给出，伴随单位及余单位的卷积箭头是核同构。若在全部对象上作用为同构，锥的核在所有普通点的导出纤维为零即可；等变输入用从普通点结构层诱导的对象检验，等于检验忘掉等变后的全部普通点。故核上的共轭与对对象的作用相容。

设 $a\in H^1(T_S)$，考虑 324 使用的
$$
                    a\lrcorner\operatorname{At}+a\lrcorner\beta .
$$
沿对角理想的一阶加厚给普遍 Atiyah 箭头，复合 $a$ 再加上标量项，故确为二次核类。参见 [Huybrechts–Thomas §§2–3](https://arxiv.org/pdf/0805.3527)。将它搬运到上式，所得恰落在
$$
             H^1(T_B)\ \oplus\
                \bigoplus_{\alpha\in B[2]}\mathbb C_\alpha .         \tag{1}
$$

先对一枚非二挠点诱导的结构层测试，它由 $\Psi$ 送到 $S$ 的一点结构层。两端的几何一阶形变评价均为零，因为局部自由坐标上点可以随动；二次标量亦在该点上为零。十六项支撑不交。对角的最后一项对该点的局部 Koszul 取值就是常双向量本身。故该项为零。

再取两份 $\mathcal O_B$，一份正标架、一份负标架，分别送到 $\mathcal O_S,\mathcal O_S(-\delta)$。在这两份上 $H^1(T_B)$ 作用为零，因为这是对角一阶加厚给出的 Atiyah 作用，而结构层的一阶 jet 分裂。$H^2(\mathcal O_B)$ 在两份上作用相同，传到 $S$ 后用同一同构
$$
                       (q^*)^{-1} f^*: H^2(\mathcal O_B)\longrightarrow
                                              H^2(\mathcal O_S).
$$
确实两端一维，吹起及双盖拉回均单，按投影公式在 $q_*\mathcal O_{\widetilde B}$ 的两张直和项上都是上述标量。十六项因改变角色作用相反。因此若 $H^2(\mathcal O_B)$ 分量为 $b$，则
$$
           2(q^*)^{-1}f^* b
               = a\lrcorner(\beta+(\beta-\delta))=0 .
$$
从而 $b=0$，证得 (1)。当 $a$ 遍历全部曲面切空间时得到 (1) 全部二十个维数。因为若该作用全零，在每枚 $\mathcal O_D(-2)$ 上读 $H^1(N_{D/S})$ 即知 $a$ 对每枚 $D$ 的法读数为零，按 318 的张满性和曲面交型非退化得 $a=0$。

加回 $A$ 时，环面自身的切向仍通过 $H^1(T_A)$ 的同一 Atiyah 作用。因而 329 的二阶目标在普通环面坐标中只用两侧常切向及十六枚反演核箭头。尤其没有未知的二次标量漂移。这里并未任意指定与给定 $a$ 配对的环面切向，也未把十六个系数当成在极化约束后仍可任取；同步问题仍要求用同一条 Kuga–Satake 族产生的整份输入。
