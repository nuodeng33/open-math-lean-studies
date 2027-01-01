# 用实际三维翻转让直和层沿整条弧延拓

沿 [342](./342-root-square.md)。这一步取一条真正光滑的复解析参数盘，结果给实际相干层平坦族，因此也给任意阶厚化上的表示。先将中心整线扭转说明白，避免把变形后已不再代数的线当作全程线丛。

取极化阿贝尔曲面族 $\mathcal B/\Delta$，中心 $B$，及阿贝尔簇族 $\mathcal A/\Delta$ 和满同态 $R:\mathcal A\to\mathcal B$，中心如 342。在 $\mathcal B$ 的 Kummer 曲面族 $\mathcal S$ 上记基参量为 $t$，中心 $S$。设对所选的每枚互不相交曲线 $D_i$ 有
$$
                             (z,H_{w_i})\ne0 ,
$$
$z$ 是 $\mathcal B$ 的一阶周期变化。令 $D=\sum D_i$。则存在翻转后的光滑曲面族 $\mathcal S'/\Delta$，非中心纤维不改，中心仍识别为 $S$。在换底 $t=s^2$ 后，存在实际平坦层族，其中心为
$$
                P\otimes\mathcal O_S(-D)
                =\mathcal O_Z(-D)\ \oplus\ \bigoplus_{i,u}
                                            \mathcal O_{W_{i,u}},
$$
非中心为原始 Kummer 图结构层。不需要原层与换层像的平均。

## 一　曲面总空间

原始 Kummer 族周期一阶为 $m(z)/2$，把 $q^*\sigma_S=f^*\sigma_B$ 在族上微分即得。它与 $D_i$ 的配对为 $(z,H_{w_i})/2$。因此
$$
  0\to\mathcal O_{D_i}(-2)\to N_{D_i/\mathcal S}
                                  \to\mathcal O_{D_i}\to0
$$
不分裂。该扩张正是曲面法向 Kodaira–Spencer 读数；在 $H^1(N_{D_i/S})$ 上用辛形式识别后配对如上。故中项为 $\mathcal O(-1)^2$，由射影线分裂或基本扩张式。吹起全部 $D_i$，每个例外面为 $\mathbf P^1\times\mathbf P^1$，法线为 $\mathcal O(-1,-1)$。沿另一族射影线作解析收缩，记为
$$
             \mathcal S\xleftarrow{b}\widehat{\mathcal S}
                                     \xrightarrow{b'}\mathcal S'.
$$
这是标准 Atiyah flop，使用 Nakano 的反吹起准则，参见 [Huybrechts 第 11 章](https://homepage.mi-ras.ru/~akuznet/homalg/Huybrechts_Fourier-Mukai_transforms.pdf#page=134) 及 [Hacking–Keating 第 46 页](https://paulhacking.github.io/hms_k3.pdf#page=46)。这里只用解析收缩。

严格变换 $S$ 仍为 $S$，在例外面上切出的截面来自法线中 $\mathcal O(-2)\subset\mathcal O(-1)^2$，由一对无共同零点的一次式给出。故向两因子均同构。收缩后严格变换仍嵌入：它在第二投影的微分核上没有切向，故点单射且浸入；中心除子在严格变换一般点重数一，下降后的 $t$ 无别的零分量，故新族光滑。

两族的平坦标记在中心相差 $G$。确实，取非中心同一二次类、在两族上各自延拓，拉到共同吹起后仅差例外面类。将第二份拉回同第一份相比，按 $b'$ 收缩而 $b$ 同构到 $D_i$ 的 $\mathbf P^1$ 曲线取次数，须多加每枚例外面乘原类与 $D_i$ 的交数。再限至严格变换就是反射公式。因此新族周期正是 342 的 $s$ 方向（此处指该页的周期导数，尚未换底）。

## 二　图的极限是约化的两类支撑

在原族中取相对图 $\mathcal Z$，由 $\mathcal A$ 沿 $Rx\in\mathcal B[2]$ 吹起而得。它到 $\mathcal S$ 平坦，因为 $\mathcal Z\to\widetilde{\mathcal B}$ 是满同态的光滑换底，其后接有限平坦双盖。作
$$
                    \widehat{\mathcal Z}=
                  \mathcal Z\times_{\mathcal S}\widehat{\mathcal S}.
$$
这张空间对盘平坦，且是沿 $Z$ 上的 $C_{i,u}=Z\cap W_{i,u}$ 同时吹起，因为吹起与平坦换底交换。各个 $C_{i,u}$ 光滑不交。它们到 $H_{v_i,u}$ 同构，因为 $F_{w_i,t_i}$ 到原椭圆纤维同构。中心有原图 $Z$ 和额外的
$$
                      C_{i,u}\times\mathbf P^1
$$
各一次，交是 $C_{i,u}$ 的一枚截面。

经 $b'$ 和到 $\mathcal A$ 的投影，$\widehat{\mathcal Z}$ 映向 $\mathcal S'\times_\Delta\mathcal A$。中心的 $Z$ 按第一节仍闭嵌入，其余每一份同构地映至 $W_{i,u}$，交的截面正是它们与 $Z$ 的原来概形交，由 321 的正规方程可验。这说明中心映射是闭嵌入：按两支并的结构层正合列即为概形论并。全族映射适当而纤维有限，故有限；将结构层映入它的有限直像，中心满射且别处满射，Nakayama 给全程满射。遂得真实嵌入的平坦族，中心层记为 $\mathcal F_0$，有
$$
          0\to\mathcal O_Z(-D)\to\mathcal F_0
                     \to\bigoplus_{i,u}\mathcal O_{W_{i,u}}\to0 .
$$

## 三　一次换底即能得到分裂中心

记 $U=\mathcal O_Z(-D), V=\bigoplus\mathcal O_W$。将上述结构层换底 $t=s^2$ 得 $\mathcal F$，取 $\mathcal L=\ker(\mathcal F\to V)$，$V$ 视为中心推前。$\mathcal L$ 仍平坦，因基为光滑曲线。模 $s^2$ 的全环境及 $\mathcal F$ 都是常值的双数拉回。因而在 $\mathcal F/s^2\mathcal F=\mathcal F_0\oplus s\mathcal F_0$ 内，
$$
       \mathcal L/s^2\mathcal F=U\oplus s\mathcal F_0,\qquad
          s\mathcal L/s^2\mathcal F=sU .
$$
取商得到中心 $U\oplus V$，确为普通相干层的分裂。非中心纤维不变。

从 $\mathcal S$ 上的平坦有理 $(1,1)$ 类 $\delta/2$ 出发，在新标记下成为
$$
                        \beta'=G\beta=\beta+D
$$
于中心，因为 $\delta D_i=2$。故以新族这一平坦 $(1,1)$ 类修正后，中心恰有
$$
                    v_{\beta'}(\mathcal L_0)=v_\beta(P) .
$$
所得全程相干层是普通未扭层，中心若要按 342 写成 $P$ 本身，须另在中心张 $\mathcal O_S(D)$。不声称这条线丛在原盘上延拓。
