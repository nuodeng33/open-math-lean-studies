# 61　三切双平面上，三处所需的一组准确陈数

取 [58](./58-double-plane.md) 的 S、$D,D'$、$t=2r\ge4$、U、$G_C$。记 $C,C'$ 遍历 $D,D'$。在曲面平方上取以下带交换作用的直和
$$
   E_0= U\ \oplus\
      \bigoplus_{C,C'} (G_C\boxtimes G_{C'})\otimes V_{CC'},
                 \qquad \dim V_{CC'}=8 .
\tag{1}
$$
U 的交换取 58 的自然符号。异种因子 $V_{DD'}$ 与 $V_{D'D}$ 互换，同种因子用外积的自然交换乘以重数空间上的对合，要求两枚重数对合各自的迹都是零。记
$$
                    m=3t=6r,\qquad R=m^2 .
$$

**陈数结论。** 设 E 为保持 (1) 的等变拓扑类的任意交换等变向量丛。在有序吹起 $\rho_0$ 及二次商 q 下令 $\mathcal B=(q_*\rho_0^* E)^+$。则
$$
       \boxed{\
             \operatorname{rk}\mathcal B=R,\qquad
             \frac{c_1(\mathcal B)}R
                =\frac{6\mu(h)+\delta}{2m}-\frac{\delta}2,\qquad
             \kappa_2(\mathcal B)=-\frac{R+7}{8}C_X .
              \ }
\tag{2}
$$
这里 $X=S^{[2]}$，$C_X=c_2(X)/3$。这个结论只涉及数值，(1) 的直和直接下放并不稳定。存在合适的箭头才是下一步的几何问题。

## 1　吹起前的两份读数

写 $P=[\mathrm{pt}]_1+[\mathrm{pt}]_2$，$\mathfrak d=[\Delta]-P$。由 $U$ 的公式和
$\operatorname{ch}G_C=(r,C,-r[\mathrm{pt}])$，直接加总得
$$
 \begin{aligned}
         \operatorname{rk} E&=t^2+32r^2=R,\\
         a=c_1(E)/R&=(h_1+h_2)/t,\\
         \operatorname{ch}_2(E)&=(-R+1)P-\mathfrak d+9h_1h_2.
 \end{aligned}
$$
混合除子项中，所有外积的和为
$8(D+D')_1(D+D')_2$。故
$$
          \kappa_2(E)=\operatorname{ch}_2(E)-R a^2/2
                      =-(R+7)P-[\Delta].
\tag{3}
$$
再在对角上用带号迹读秩与一陈。除 U 外，异种位置成对互换，同种位置的重数迹为零。因此由 [58 第一节](./58-double-plane.md) 得
$$
                  \operatorname{trank}=3t=m,\qquad
                       \operatorname{trch}_1=6h=m\,a|_\Delta .
$$
即负特征丛 N 的秩 $b=(R-m)/2$，且 $c_1(N)=b\,a|_\Delta$。后一个等式单靠秩迹无法推出。

## 2　下降的二陈修正

在吹起上仍用 a、P 表拉回，例外除子记 F，$\iota:F\hookrightarrow\widetilde Z$，$p:F\to\Delta$。负特征方向的局部截面须乘例外局部方程，故有正合列
$$
          0\to q^*\mathcal B\to\rho_0^* E\to\iota_*p^*N\to0 .
$$
将陈特征都乘 $e^{-a}$。右项到余维二为 $bF-bF^2/2$，因为 N 的斜率修正已完全抵消。于是 $q^*\mathcal B$ 的斜率为 $a-(b/R)F$，再扣去剩余斜率的平方项得
$$
          q^*\kappa_2(\mathcal B)
               =\rho_0^*\kappa_2(E)+\frac{b(R-b)}{2R} F^2 .
$$
利用 $F^2=-\rho_0^*[\Delta]$，$b(R-b)/(2R)=(R-1)/8$，以及 [54 第一节](./54-half-square.md) 的 $q^*C_X=8P-F^2$，即得 (2)。

## 3　实际稳定性所缺的有限输入

若 (1) 上有满足 [60](./60-cycles.md) 两条假设的交换不变 Ext 一次矩阵，那么由该篇得到同等变拓扑类的真实变形，下降丛在一个非空 Kähler 开锥稳定，且满足 (2)。这里“同一等变拓扑类”可直接从改变 Dolbeault 算子但不改光滑丛与交换作用看出。也可先把变形沿整个参数小圆盘下放，得到全纯向量丛族。

另一种足够的输入是 [59](./59-triangular.md) 的严格升次表示，在其所有交换不变子表示上，斜率向半例外方向扰动后均为严格不等式。此时须另检验扰动方向和等号子对象。本篇没有从数值反推任何一种输入的存在。
