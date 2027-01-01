# 按每个几何支撑保留法障碍，再以真实一次乘积作关系

承接 [317](./317-kummer-graph.md)–[319](./319-two-arrows.md)。以下先在 $K=\mathbf Q(\zeta)$ 的**整**行上作几何，随后用有限换底处理有理坐标。目标是判断逐支撑的一次法障碍，在允许成对箭头的两个复合同时进入对角之后，还有多少是真正独立的。这里只把每个同支撑的矩阵对角取迹，尚未令其它分量消失。

## 一　允许任意满秩整数阵

$X=S\times A,\ A=E^g$。给 $R\in M_{2,g}(O)$ 秩二，$a\in A_0$ 为挠点。取
$$
        Z=Z(R,a):\qquad f(y)=R x+a,\qquad
                  (y,x)\longmapsto(q(y),x)\in X .
$$
这是 $A$ 沿 $Rx+a\in A_0[2]$ 吹起后的闭嵌入。理由是 $R$ 光滑满，吹起与此换底交换，嵌入由 317 的恒等图沿 $Rx+a$ 换底得到。即使 $\ker R$ 不连通亦可用。另取
$$
    W=W(D,v,s)=D\times\{v x=s\},\qquad
       D=D_{w,t},\quad t\in E[2],\quad s\in E_{\rm tors}
$$
其中 $w\in O^2,v\in O^g$ 为本原行。仍取 $P_Z,Q_W$ 为 317 的两种层。扭后无其它项继续成立，因为整个图及其核为 317 对应图及其核的光滑反拉回，缺少的切丛项为平凡的相对切丛。下文一律取复系数。

记 $p:Z\to\widetilde A_0$ 为投影。选 $q^*\sigma_S=f^*\sigma_0$，$c_0=\int_{A_0}\sigma_0\bar\sigma_0\ne0$。沿图有
$$
 N_{Z/X}=p^*\Omega^1_{\widetilde A_0},
$$
这是用 $\sigma_S-\sigma_0$ 在原始四维积上识别，再反拉。对每张支撑 $Y=Z,W$，记
$$
             U_Y=\mathrm{im}\left(H^1(X,T_X)\to H^1(Y,N_{Y/X})\right)
$$
为实际环境一阶形变产生的法类。

* 图上 $U_Z$ 含 $G_R(s)=p^*q^*s$，其中 $s\in H^{1,1}(S)$ 任取，由 $\kappa_S\lrcorner\sigma_S=s$ 实现。另取 $A_0$ 的全纯一次常系数形式 $\ell$、$A$ 的反全纯一次常系数形式 $\bar h$，有
$$
      F_R(\ell,\bar h)=p^* f^*\ell\otimes\bar h|_Z .
$$
这里指一次层上同调的乘积。它们由环面形变实现，因为 $R$ 的切映射满，故能任意指定 $-\iota_{R u}\sigma_0=\ell$，再取 $u\otimes\bar h$。这两类生成 $U_Z$，且若 $\bar h$ 来自 $R$ 的两行张成，第二类已经属于第一类，因 $q^*$ 使两份二次群同构。反之，模前一类后第二类没有别的关系。可取与 $R$ 两行相补的 $g-2$ 行，沿由此得到的环面等源反拉到积，再用 Künneth 看常一次形式与另外位置的一次乘积。作此检查时等源在 $A_0$ 一侧可为非平凡覆盖，原常一次形式反拉仍单。

* $W$ 上 $U_W=H^1(N_W)$，为 $H^1(D,\mathcal O_D(-2))$ 和 $H^1(H_{v,s},\mathcal O)$ 之和。第一项由 $S$ 形变限制到 $D$，其对偶是曲线类，非零。第二项由常矩阵在 $v$ 方向读出后，限到 $\ker v$。两项均满。

## 二　不需要预设局部到整体退化

给支撑 $Y$ 与所取的层 $P$。局部到整体谱序列的首个过滤为二次自扩张中局部为零的部分。其到 $H^1(Y,N_Y)$ 的读数良定义，因为这一格无入微分；核来自 $H^2(\mathcal O_Y)$。用 $\alpha_P$ 表 Atiyah 类。环境形变 $\kappa$ 评价为 $\kappa\lrcorner\alpha_P$，其一次读数就是 $\kappa|_Y\bmod T_Y$，合计一个统一约定号。确实在切开坐标的开片重叠上，用向量场微分两条方程并模自身理想，便是法层上的两枚值；线丛的平凡化只影响下一层。取对应约定号。

在 $U_Y$ 上定义
$$
             d_Y(\kappa|_{N_Y})=\kappa\lrcorner[Y]\in H^{1,3}(X).
$$
可以用**任何**具有同一一次读数的局部为零二次自扩张 $z$ 计算，公式是
$$
           d_Y=\operatorname{Tr}(z\,\alpha_P)
$$
差一个固定的非零规范常数。对评价类本身，这由
$\operatorname{ch}_2(P)=\tfrac12\operatorname{Tr}(\alpha_P^2)=[Y]$
及循环迹得到。对两个代表之差，因它来自 $H^2(\mathcal O_Y)$，与 $\alpha_P$ 相乘后局部 Ext 次数至多一，故迹为零。

最后一点的范畴解释为，层内导出 Hom 支撑在 $Y$ 上，故迹向 $\Omega^1_X$ 的箭头先经 $\mathbf R\underline\Gamma_Y\Omega^1_X$。局部完全交余维二使后者在二次以下为零。从局部 Ext 次数零的截断先乘 $\alpha_P$ 再取迹，按通常截断的正交就得零，取超上同调后也是零。

因此对任意两份这样的支撑及层，若有双向一次箭头 $a,b$，每个复合局部为零且一次读数属 $U$，则
$$
                    d_Y([b a])+d_{Y'}([a b])=0.                     \tag{1}
$$
这里方括号表示一次读数。可把两箭头放在同一个矩阵 $D$ 中。总次数一的 Atiyah 类以分次符号同 $D$ 交换（把目标移位一次时带负号），而 $D\alpha$ 的总次数二。将 $\operatorname{Tr}(D^2\alpha)$ 中第一枚 $D$ 循环到末端，再与 $\alpha$ 交换即得自身的负值。

## 三　用坐标读这张表

分解目标为
$$
 H^{1,3}(X)=
 \bar\sigma_S\otimes H^{1,1}(A)
 \;\oplus\; H^{1,1}(S)\otimes H^{0,2}(A)
 \;\oplus\; H^{1,3}(A).
$$
在 $W$ 上，两项法类由 $d_W$ 分别同构到
$$
     \mathbf C\,\bar\sigma_S\otimes H_v,\quad
           D\otimes(\bar v\wedge H^{0,1}(A)),
$$
这里 $v$ 同时表示相应行的全纯一次形式，取 $E$ 上统一基。这立即由微分 $D\otimes H_v$ 得到。

对 $Z$，沿 $S$ 作一次微分得到
$$
 d_Z(G_R(s))=\frac{2}{c_0}
       \left(s\otimes R^*\bar\sigma_0
             -\bar\sigma_S\otimes R^*f_*q^*s\right).                   \tag{2}
$$
具体地中间 Künneth 项为 $\sum m(b^\vee)\otimes R^* b$，取 $A_0$ 二次群的对偶基。$m(\sigma_0)=2\sigma_S$ 且 $\int_S\sigma_S\bar\sigma_S=c_0/2$。对 $(1,1)$ 项用其与 $\sigma_S$ 的积为零后微分，即得负号项。特别是 $s=D_{w,t}$ 时末项中 $f_*q^*s=H_w$。

另有
$$
 \operatorname{pr}_{A}d_Z(F_R(\ell,\bar h))
          =\frac{2}{c_0}\,R^*\ell\wedge R^*\bar\sigma_0\wedge\bar h      \tag{3}
$$
按 $\kappa\lrcorner(-)$ 取 $\bar h\wedge\iota_u(-)$ 的约定。只需对 $2R^*o_{A_0}$ 求导。式 (2)(3) 也说明 $d_Z$ 在 $U_Z$ 上单射，因 (3) 正好检测模内两行后的全部 $F$，(2) 又检测全部 $G$。

下文将 (1) 给出的实际关系放入各 $U$ 的直和中，核对是否还漏掉由全体积类相消所需的方向。暂时不把不同箭头间的其它乘积算作零。
