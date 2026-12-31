# 在一个固定乘积上强迫每条本原闭路非平凡 II　两枚光滑边界足够

接 I。用 $\widetilde X=A\times X$，$\widetilde Y=A\times Y$，$m=kM$，有 $\dim\widetilde X=2m$，$\dim\widetilde Y=2m-1$。在 $X$ 上仍使用 W1186 的高次完整截面族，**只有末份 $Y$ 移动**。$\widetilde Y$ 在 $\widetilde X$ 上是拉回除子，不是充足除子。以下凡涉及弱 Lefschetz 的地方都只在原始 $Y\subset X$ 上使用。

**结论。** 存在事先固定的两枚光滑、不交、不可约的 $m-1$ 维子簇 $B_+,B_-\subset\widetilde Y$，有相同的上同调类、希尔伯特多项式与全部霍奇数。设 $B=B_+\cup B_-$，
$$
  \widetilde K_B=H^{2m-1}(\widetilde Y\setminus B)
                     /\operatorname{im}H^{2m-1}(\widetilde X),\qquad
  V=H^{M-1}(Y)/\operatorname{im}H^{M-1}(X).
$$
取 $\widetilde K_B$ 中任一份边界为 $B_+-B_-$ 的 $x$。对每一条在 $V$ 上为恒等的原始闭路 $\gamma$，将它选在两枚固定原簇分量都横截移动截面的开部。则在 Poincaré 对偶给出的识别下
$$
 \boxed{\quad (\gamma-I)x=-c\,\tau_\gamma\circ W_*
        \quad\text{于 }\operatorname{Hom}(H^a(A),V),\qquad c\in\mathbb Z_{>0}.\quad}   \tag{1}
$$
这里整体符号取决于相对锥的边界约定。$\tau_\gamma:P\to V$ 是 W1169 在普通相对群上定义的位移。由 I 的满射，
$$
             (\gamma-I)x\ne0\ \Longleftrightarrow\ \tau_\gamma\ne0 .
$$
特别，对任一非零本原有理霍奇类 $\lambda$，用交型与 $\lambda$ 校准的闭路都使这**同一份** $x$ 发生非零位移。无需先构造配到 $\lambda$ 的代数循环。删掉其中任一枚分量则位移为零。两枚一起时，位移算子在开截面商上的秩恰为一，尽管它对不同 $\gamma$ 产生的单个输出可记录整个矩阵 $\tau_\gamma$。

## 一　把许多图像压成两枚分量

在 $\widetilde X$ 上固定很丰沛丛 $L$。将 W1173 的构造用于 $0$ 及 I 的已知真实循环 $W$。那里对给定原簇类的本原性只用于推出 $\widetilde Y$ 上的限制为零并验证非空。这里第一件由 I 已经成立，第二件可用足够大的正扭转。因此有两枚光滑不可约 $m$ 维原簇 $Z_\pm\subset\widetilde X$，满足
$$
             [Z_-]=b\,c_1(L)^m,\qquad [Z_+]=b\,c_1(L)^m+c[W].
$$
两者横截 $\widetilde Y$。令 $B_\pm=Z_\pm\cap\widetilde Y$。各截面的光滑、不交、连通来自在光滑连通 $\widetilde Y$ 上取独立一般退化矩阵，以及关联丛的充足性。这里使用的是 $L$ 的正扭转与 $\mathcal O_{\mathbb P^N}(1)$ 的外张量，不要求 $\mathcal O_{\widetilde X}(\widetilde Y)$ 充足。在 $\widetilde Y$ 上各列陈特征相同，故 W1173 的数值结论仍成立。非空性也可直接从 $[B_\pm]=b\,c_1(L|_{\widetilde Y})^m$ 看出。

对固定 $Z_\pm$，同时保持横截、两枚截面不交是含所取 $Y$ 的非空 Zariski 开条件。必要时取其连通部分。可用相对 Ehresmann 平凡化和沿两份不交子簇的同痕延拓。此开部基本群满射到完整光滑底基本群。每条 $\gamma$ 都有代表，不需依赖当前代表改变 $Z_\pm$。原簇基本类给两份平坦相对提升 $e_\pm$，其端点为 $([Z_\pm],[B_\pm])$。

## 二　乘积上恰好保留哪些消失项

对普通相对群有 Künneth 分解
$$
  \widetilde E_0=H^{2m}(\widetilde X,\widetilde Y)
       =\bigoplus_j H^{2m-j}(A)\otimes H^j(X,Y).
$$
对 $j<M$，相对群消失。对 $j>M$，$H^{j-1}(X)\to H^{j-1}(Y)$ 满射，故 $H^j(X,Y)$ 嵌入固定群 $H^j(X)$，没有位移。所述满射在 $j-1\ge M$ 由 $i_*$ 同构和硬 Lefschetz 的极化乘法满射得到。能变化的惟一部分为
$$
                     H^a(A)\otimes E_0,\qquad E_0=H^M(X,Y).
$$
同样，
$$
    \widetilde V=H^{2m-1}(\widetilde Y)/
               \operatorname{im}H^{2m-1}(\widetilde X)=H^a(A)\otimes V.
$$
它在本页允许的闭路下固定。由于 $\dim B=m-1$，$H_B^{2m-1}(\widetilde Y)=0$。普通相对群嵌入开相对群。开闭长正合列给出
$$
             0\to\widetilde V\to\widetilde K_B
                      \longrightarrow\mathbb Q[B_+-B_-]\to0.
$$
末项恰一维，因为两份基本类相等且非零。删掉其中一枚时末项为零。

## 三　逐项读出目标

把 $x$ 看作 $H^{2m}(\widetilde X,\widetilde Y\setminus B)$ 中绝对像零的向量。$x-e_++e_-$ 的边界为零，因而它来自 $\widetilde E_0$，绝对像为 $-c[W]$。在 $A$ 上与任意 $\beta\in H^a(A)$ 做杯积并积分，所得为普通 $E_0$ 中绝对像 $-cW_*(\beta)$ 的一枚提升。此运算在局部系统上相容，于是
$$
       \int_A\beta\cup(\gamma-I)x
           =\int_A\beta\cup(\gamma-I)(x-e_++e_-)
           =-c\,\tau_\gamma(W_*(\beta)).
$$
Poincaré 对偶非退化，得 (1)。此处只对计算位移后的 $\widetilde V$ 和先前的普通相对向量做沿 $A$ 的积分，没有假设开补本身可沿 $A$ 直接投回 $Y$ 的某个真开部。

## 四　为何尚未回到 W1186 的原问题

式 (1) 所检测的是 $\widetilde Y=A\times Y$。若只允许原来的 $Y$，要通过这一对应取回一枚代数穿孔，就得找到一枚适当的**代数** $\beta$ 使 $\tau_\gamma(W_*\beta)\ne0$。I 的矩形取值只保证一枚有理上同调向量。对给定有理霍奇 $p\in P$，$W_*$ 经 Tate 扭转是纯霍奇结构满射，故可分裂并取得一枚有理霍奇 $\beta$，但其代数性并不随之成立。

如果 $\beta$ 确实代数，那么把相应的原簇循环与 $W$ 相交再投回，得到 $P$ 中实际代数方向。反之若该方向在 $X$ 上原本代数，W1173 已能直接构造原簇中的两枚分量。故这里没有证明一般有理霍奇猜想。新的无条件现象是所有普通本原位移可由一个固定辅助乘积和一对实际的中次开截面边界同时检测，连非霍奇方向也能检测。
