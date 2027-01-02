# 从九十枚位置送到另一张六十度除子，原环上的正交余商同构

沿 [463](./463-prym-residue.md)，取 $T=(\phi)_0$。它是 $Y$ 上相对次数六十的有限平展除子，缩开即可，因为中央是五盖的六十个单分歧点。$T$ 与 $Z_1$ 不交，下面不为它的点添加有序标号。

令
$$
   \mathcal E=\bigoplus_i A|_{z_i},\qquad
   \mathcal F=\pi_{T,*}\big(A(T)|_T\big)
$$
为底上的两份向量丛，第二式的 $\pi_T$ 指 $T$ 到**参数底**的有限态射。前者的型就是 $B_{\mathcal E}=\operatorname{diag}(k_i)$。后者在 $T$ 取两份给定主部，以 $u,v$ 作各自局部提升，令
$$
                    B_{\mathcal F}=\sum_{T}\operatorname{Res}(uv\tau),
                           \qquad \tau=\phi/H .
$$
这一定义用的是留数后的有限迹。因 $\tau$ 在每处恰简单零，留数只读两份简单极点的主部，不随提升改变；各处非退化，由平展局部计算即知。

## 一　同一张七十五维迷向平面

取 $H^0(Y,A(T))$ 在 $Z_1$ 上求值，同时在 $T$ 取主部。像 $\mathcal C\subset\mathcal E\oplus\mathcal F$ 对两型的直和全迷向，由两截面乘 $\tau$ 的总留数为零。次数一百零五给截面恰七十五维，且组合映射单，因为核为 $H^0(Y,A(-Z_1))=0$。故为一张真正的极大迷向子丛。

两端交为
$$
     U=\mathcal C\cap\mathcal E=H^0(Y,A),\qquad
     V=\mathcal C\cap\mathcal F=H^0(Y,A(T-Z_1))
                                \simeq H^0(Y,K_Y A^{-1}).
$$
后一个同构按 $\mathcal O(T)=K_Y M$、$\mathcal O(Z_1)=A^2M$。两者秩分别为十九及四，因为 $K_Y A^{-1}=L$。这些尺寸在一份共同开部不变。于是
$$
      U^\perp/U\ \simeq\ V^\perp/V
                     \quad\text{为反等距，双方秩均为五十二}.           \tag{1}
$$
事实上 $\mathcal C$ 在两端投影分别包含于 $U^\perp,V^\perp$，秩为 $75-4,75-19$，故逐点满射到所说子丛。再模两端的 $U,V$，余下的平面必为同构的图。其迷向性给出反等距。

## 二　只有一份显式的六十阶行列式

在局部环中对 $U$ 取对偶补平面，再逐次减去配对矩阵的一半，可分出十九份双曲对；对 $V$ 同理。由 (1) 得
$$
        \prod_i k_i\ \equiv\
                 \det B_{\mathcal F}\pmod{(\mathcal O^\times)^2}.      \tag{2}
$$
这里负号为复数平方，且 (1) 秩偶。该式对任一正则标架成立。特别当 $T$ 上 $A(T)|_T$ 取一标架，$B_{\mathcal F}$ 是相应有限平展代数 $B$ 的加权迹型

$$
                      (a,b)\mapsto\operatorname{Tr}_{B}(d\,ab).
$$
故行列式的平方类为 $\operatorname{disc}(B)\operatorname{Nm}_{B}d$，不得直接略去第一个因子。取主部标架后，$d$ 在单根处就是两枚同一主部相乘再乘 $\tau$ 的留数。对局部环而言 $B$ 半局部，一维模的标架存在。

回到 [451](./451-central-derivative.md) 的修正，若
$$
                     \det B_{\mathcal F}\cdot\prod_i d_i^*
$$
为函数域的平方，便由 463 与 [normal 374](../PeriodTest/374-exact-units.md) 得实际 K3 体积。这里仅将**一因子**约去十九对，再给出另一几何位置的读数；未把 $\prod d_i^*$ 当作平方。沿整个中央 $Z$ 两者乘积确为单位平方，由 463 末段及 (2) 即知。

用 $T$ 的意义在于极点只在六十枚位置，且直接位于一张椭圆底五盖的典范系变动上。若改用一般的单位关系，通常并不具备前述七十五维共同平面。
