# 80　全部三十二行坐标上的精确系数及首个新增项

接[第 79 份](./79-crossed-Fourier.md)。第 1 节直接核对旧八列和新增一列在全部二式上的系数。第 2 节给出不依赖高阶枚举的首项证明。第 3 节才作真实的曲面变换。注意曲面点行乘一份环面二式原本是三阶陈数，不能当作二陈混合映射。

## 1　整数外代数计算

为和主册一致，$W,M_i$ 使用[第 79 份](./79-crossed-Fourier.md) (1)。按[第 79 份](./79-crossed-Fourier.md) (3) 在 $x,y'=Ry$ 上收缩。设 $t=k^2/l$，$k$ 是[第 79 份](./79-crossed-Fourier.md)中选起始稳定因子的共同乘数。记
$$
 \begin{aligned}
 A(t)&=1+28t^4+198t^8+28t^{12}+t^{16},\\
 C(t)&=-9t^2+14t^4-119t^6+228t^8-119t^{10}+14t^{12}-9t^{14},\\
 P(t)&=1+\tfrac72t^2+\tfrac{35}2t^4+42t^6+42t^8+
                                    \tfrac{35}2t^{10}+\tfrac72t^{12}+t^{14}.
 \end{aligned}                                                       \tag{1}
$$
把 $k$ 的齐次次数暂时提出，$\mathcal R_t=\exp(t\Lambda_D)$，$M(x)=-m\sum_i\epsilon_i\xi_iM_i(x)/2$ 为曲面二次行。收缩后取环面实零次、二次，分别为
$$
 \begin{array}{c|cc}
   \text{输入} & [\mathcal R_t]_0&[\mathcal R_t]_2\\ \hline
    W(x)W(y)& A & A'D/16\\
    M(x)W(y)+W(x)M(y)&0&-m P(t)\,\gamma_{8,\oplus}\\
    M(x)M(y)& C p_X& C'D\,p_X/16.
 \end{array}                                                       \tag{2}
$$
其中 $\gamma_{8,\oplus}=\sum_i\epsilon_i\xi_i\mathcal P_i/2$。下标指输出环面次数。表中没有省掉二式上垂直目标的分量。它们逐项为零。

[复算脚本](./grow8_all_terms.py) 直接调用主册原始八向表。若输入外单项式分别用十六位掩码 $I,J$ 表示，$K\subseteq I\cap J$ 为缩掉的公共指标，贡献 $t^{|K|}$ 乘外积符号到余下的 $I\setminus K,J\setminus K$。留下零个指标需 $I=J=K$。留下两个指标时，或者 $I\triangle J$ 恰有两位且 $K=I\cap J$，或者 $I=J$ 且 $K$ 少一位。符号指数是
$$
 \binom{|K|}{2}+|K||I\setminus K|+
                \#\{(a,b):a\in I\triangle J,\ b\in K,\ a<b\} .
$$
这是按成对移去指标时跨越的余下字母数。完整脚本逐项断言 (2)，使用有理算术，并检验在 $0<t\le1/10$ 时 $(C/A)'<0$。后者只用 $C'A-A'C$ 的线性系数为 $-18$，其余项除 $t$ 后各自绝对值在 $1/10$ 处的和小于二。

[第 79 份](./79-crossed-Fourier.md)共同乘数将初始环面 $j$ 次项乘 $k^j$，留零次或二次时分别得到 $t=k^2/l$ 或整体 $k^2$ 再用同一 $t$。设[第 79 份](./79-crossed-Fourier.md)起始稳定项的曲面点系数为 $-\tau_0$。除 $A$ 并扣去一陈，曲面中心为零，环面中心是 $k^2 A'D/(16A)$。使用 [曲面输入 02](../KummerInput/02-transform.md) 第 4 节的居中 Mukai 记号
$$
       Z=(1+p_X)e^{-c_1/r}\operatorname{ch}/r=(A_0,M,D_*).
$$
则 (2) 给
$$
 \begin{aligned}
          M_2 &=-m k^2\, (P/A)\gamma_{8,\oplus},\\
          (D_*)_2 &=\tfrac{k^2}{16}(C/A)'D,\\
          (D_*)_0 &=1-\tau_0+C/A .
 \end{aligned}                                                       \tag{3}
$$
曲面点的原系数乘纯表一项，恰在第二行扣环面中心时消掉。这里 $D$ 是交叉二式，$D_*$ 是曲面点行的整个向量。

## 2　首项的独立验证

$M(x)M(y)$ 在环面四次是
$$
           (m^2/2)p_X\sum_i\epsilon_i P_i(x)P_i(y).
$$
改用 $y'=Ry$ 后第二份多出 $\epsilon_i$。每份 $P_i$ 的平方矩阵是 $-1$，故
$$
    \Lambda_D\big(P_i(x)P_i(y')\big)
                =-\sum_a(\iota_aP_i(x))(\iota_aP_i(y'))=-D .
$$
于是 $\big[(D_*)_2/k^2\big]'_{t=0}=-4m^2 D=-9D/8$。这解释了为什么八个原方向没有正负抵消。另一方面，$W(x)W(y)$ 和 $M(x)W(y)+W(x)M(y)$ 的环面四次只有单侧位置，被一次交叉收缩杀掉。故原来八列没有一阶损失。即使仅用首项，后面的正增益已足以在足够小的正 $t$ 上严格越过五。

## 3　用一条额外曲面轴抽取这个三阶项

在 $X$ 上选单位负轴 $u_6\in U_8^\perp$，使 $\sqrt2u_6$ 有理。可取另两枚 Walsh 单位的和除 $\sqrt2$。取正整数 $b$ 使
$$
                       \lambda=-b\sqrt2\,u_6
$$
为整除子类。它与 $h$ 垂直。按[第 77 份](./77-reflections-at-fixed-polarization.md)的做法在 $H$ 上选最小正度、平方充分负的一枚整线 $v$，对应核 $\mathcal K_v$ 在 $H,R_vH$ 间稳定且两边切片都稳定。**本次故意保留 $\lambda$ 的不抵消量。**

取输入侧核切片的对偶，张到[第 79 份](./79-crossed-Fourier.md)选中的稳定丛上，再张 $\mathcal O_X(\lambda)$ 与一份首类零的大秩稳定辅助曲面丛。取任一稳定直和项 $G$。其输入每秩曲面首类加上核的输入中心恰为 $\lambda$。按 [曲面输入 54](../KummerInput/54-exact-eight.md) 第 1 节的纯曲面张量论证，(3) 的前两行不改，$(D_*)_0$ 可变，写为 $1-\tau$。具体只有 $Z$ 乘 $1+c p_X$ 的变化，因 $[A_0]_2=0$，$(D_*)_2$ 不动。高秩辅助丛选到大于其余全部被积因子秩之积，保证任一切片仅一次。输入标量剩 $\lambda$ 是原始 $(1,1)$，故在曲面上超全纯，环面标量已超全纯。输出标量用[第 77 份](./77-reflections-at-fixed-polarization.md)局部消去的方式处理。由等价及中次集中得稳定射影超全纯丛。

按 [曲面输入 02](../KummerInput/02-transform.md) 第 4 节的计算，两端核自交标记 $\kappa=1/r_v$，$s=2b^2+\tau-1>0$。此处 $s>0$ 也从非零实际秩得出。$(\lambda,M_2)=0$，所以变换后混合张量为
$$
        \frac\kappa s(R_v\otimes1)
                       \left(M_2+\lambda(D_*)_2/s\right).
$$
虽有 $\lambda$，新环面中心只是原中心减 $(D_*)_2/s$，仍超全纯。新曲面中心是 $\beta+\kappa R_v\lambda/s$，$\beta=v/r_v$。张输出侧核切片的对偶后，余下的 $\kappa R_v\lambda/s$ 是 $R_vH$ 零度有理类。按[主册 590](../590-七类顶点在一组坐标内同时承担八列.md)用纯曲面稳定丛抵消它，选稳定项。全程不动混合张量。再用 $\mathcal K_v$ 转置，第二次的 $\lambda$ 取零，按[第 77 份](./77-reflections-at-fixed-polarization.md)处理两端中心和高秩辅助丛。即使此时 $(D_*)_2$ 未消去，零 $\lambda$ 的混合项仍只乘共同正数并按 $R_v$ 送回。第二次环面新中心保持原始性，因为 $(D_*)_2$ 在当前同步作用下保持。最后曲面中心扣零。

由 $\int_X u_6\lambda=2b\sqrt2$、(3)，回到原 $h$ 以后的混合映射取同一个正倍率及负号后为
$$
        \xi_i\longmapsto\mathcal P_i\quad (1\le i\le8),\qquad
        u_6\longmapsto \rho D,\qquad
        \rho=-\frac{b\sqrt2}{8ms}\frac{A}{P}(C/A)'
             =-\frac{b}{3s}\frac{A}{P}(C/A)'>0 .
 \tag{4}
$$
剩余十三个方向读零。八轴旧项全部保留。增加的是第六枚负方向的一份严格正读数。主册真实稳定内点的 $h$ 与原 $\xi_1$ 可以不同，但 (3)、(4) 是整张线性映射，故两者的读法一致。当前构造取充分小 $t$ 可以保证 $\rho<1$，因 $\tau\ge0$ 来自任一曲面切片的去迹能量，故 $s\ge1$。

## 4　同步性及标量线

[第 79 份](./79-crossed-Fourier.md)的两份起始整表在原八轴同时转动下保持，交叉 $D$ 亦被保持，故沿它的双收缩也保持同一作用。每次使用纯曲面张量只多一个曲面点因子，不破坏不变性。曲面核先后按 $R_v$ 改标，$\lambda$ 在原八轴以外，因此最终整张去中心表仍有共同 $\operatorname{Spin}(U_8)$ 不变性。最后若要真正零一陈，可沿环面乘数覆盖使每秩环面一陈成为整类，以线扭去掉再取稳定项。也可用 [曲面输入 05](../KummerInput/05-mobile.md) 与对偶张量，统一将混合部分乘二。两者都不改 (4) 的相对系数。
