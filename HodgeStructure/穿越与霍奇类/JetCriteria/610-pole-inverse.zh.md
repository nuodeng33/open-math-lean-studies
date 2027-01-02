# 610　在一枚球里作带大小控制的 Koszul 分裂

取 [第 609 页](./609-pole-global.zh.md) 的数据，$R\ge 2$。常数随固定几何而定，允许更改。只用 $\omega=\mathrm i\partial\bar\partial\log\rho$ 作光滑背景度量，$B_v$ 为 [第 583 页](./583-pole-line.zh.md) 的全纯线丛，度量取它的原光滑度量。各个整方向用整基上的光滑丛及联络张乘，调和曲率与改联络的方程解都线性选取。因而同一自由格内的加法关系均给实际等距全纯同构。若二次类含挠，先从源格逐基选丛，所有运算仍按这同一源格计算。

## 一　标量及带线丛的求逆

先记下在 $U_{R(1+\delta)}$ 上的一个估计，$0<\delta\le1$。给 $h$ 个全纯函数 $f_i$，不妨 $h\ge1$，且
$$
                       e^{-K}\le\|f\|\le e^K,\qquad
                     K\ge 1+\log(Rh/\delta).
$$
那么在 $U_R$ 存在全纯列 $t$，$\sum t_i f_i=1,\ \|t\|\le e^{CK}$。$C$ 与 $h$ 无关。若每个 $f_i$ 是相应 $B_{v_i}$ 的全纯截面且
$$
          \max_i(1+\|v_i\|+R\|v_i^{0,2}\|)\le K ,
$$
则 $t_i$ 取相应对偶线丛，改用 $\|t\|\le\exp(C K\log(2R))$。以下给出细节。

在外球至内球之间先留 $\delta/4$ 比例的余量。对光滑系数型的计算只需固定阶导数。缩放盒与 [第 583 页](./583-pole-line.zh.md) 第二节的标架给出 $\|\bar\partial(f^\dagger/\|f\|^2)\|\le \exp(C K)$，这里先用半径为 $c\delta$ 的缩放子盒作 Cauchy 估计，在原度量换回至多损失固定幂 $R$，标架对数度量的导数以同页径向规范及标量方程同样估计。只用原光滑度量，故不需 $K\log R$。写 $E=\bigoplus B_{v_i}$，常函数情形取平凡丛。令 $d$ 为 $f$ 给出的 $\Lambda E^\vee$ 上内乘，$s=f^\dagger/\|f\|^2$，则 $ds=1$ 且 $d$ 与 $\bar\partial$ 交换，分别独立作用外幂部分和形式部分。置
$$
                  s_1=s,\qquad s_{j+1}=s\wedge\bar\partial s_j.
$$
归纳得 $d s_{j+1}=\bar\partial s_j$。每份只含 $s,\bar\partial s$ 的积，在 $j=N+1$ 或 $j=h$ 即停止，此时 $\bar\partial s_j=0$，每份的原度量 $L^2$ 范数至多 $\exp(CK)$。在 $h$ 处可由最高外幂上 $d$ 单射看出停止。

在上述略小外球上，将每个 $j\le N+1$ 的 $\Lambda^j E^\vee$ 按线丛直和逐项求 $\bar\partial$ 原像。对应其中要解的 $(0,b), b>0$，读作张上反典范丛后的 $(N,b)$。按第 583 页 (1)，乘权
$$
                    \exp\{-C_0 K(\log\rho+\rho/R)\}
$$
后，总线丛曲率至少 $\omega$，因 $P\rho=\rho\Omega$，且每份线丛只用最多 $N+1$ 项，固定反典范丛曲率有界。若全平凡则仅需权 $\exp(-C_0\log\rho)$。按 [Demailly 推论 5.3](https://www-fourier.univ-grenoble-alpes.fr/~demailly/manuscripts/analmeth.pdf#page=33) 在严格 plurisubharmonic 耗尽下作 $L^2$ 解，如 [第 584 页](./584-pole-sections.zh.md)。故在原度量 $L^2$ 下，取解算子代价至多 $\exp(C K\log(2R))$，全平凡只付 $(2R)^C$。

从最高的闭 $s_j$ 起，$j>1$ 时解 $\bar\partial u_j=s_j$，以 $s_{j-1}-d u_j$ 代替 $s_{j-1}$。新项闭且不改变再上一项所需的 $d$ 像，$d$ 的范数至多 $e^K$。各步可在弱意义下作，最终 $t$ 为 $\bar\partial$ 闭的局部可积截面，故全纯。次数只依赖 $N$。缩至内球后用半径 $c\delta$ 的缩放子盒内均值不等式，$dV_\omega$ 与缩放体积之比至少 $c' R^{-2}$，局部标架只付 $\exp(CK)$。即得所称上界。

## 二　只用 $N+1$ 枚截面

给 $N+1$ 枚线丛 $B_{v_i}$，允许有相同项，写 $K=1+\log(2R)+\max_i(\|v_i\|+R\|v_i^{0,2}\|)$。在 $U_R$ 存在全纯向量
$$
       f\in H^0(U_R,E),\quad t\in H^0(U_R,E^\vee),\quad
              t f=1,\quad \|f\|+\|t\|\le\exp(C K\log^2(2R)).              \tag{1}
$$

确实，对每枚线丛取 [第 584 页](./584-pole-sections.zh.md) 的有限截面族，把该页半径取为 $2R$。独立地用标准复 Gaussian 系数取各一个截面 $f_i$。设 $J=K\log(2R)$。在 $U_{4R}$，$f_i$ 每点的方差在原光滑度量下介于 $e^{-C J},e^{C J}$，因为从加权度量换回只付 $\exp(C J)$。按紧化体积积分和 Markov，不论原有限系数数目，至少四分之三的参数使每份 $f_i$ 的 $L^2$ 范数至多 $e^{C' J}$。于是 $U_{3R}$ 上的值与一阶导数以光滑度量计亦有同一形式的上界。导数可用原酉联络，故也给 $\|f\|$ 的 Lipschitz 上界。

取 $a=e^{-A J}$，$A$ 足够大。在 $U_{2R}$ 取网，间距 $a e^{-C''J}$，令 $C''$ 固定足够大，保证任一点至网点的短线段在 $U_{3R}$，且在上述好事件上长度足够使 $\|f\|$ 变动不超过 $a$。网点数至多 $C a^{-2N} e^{C'''J}$，由紧化实维 $2N$。任一固定网点 $\|f\|\le 2a$ 的概率至多 $e^{C J}a^{2N+2}$。故全网有坏点的概率小于四分之一。两件事同时取到，便得 $e^{-AJ}\le\|f\|\le e^{C J}$ 于 $U_{2R}$。应用第一节即得 (1)。

因此每个 $B_v$ 都是固定秩平凡丛的全纯直和项，其投影及两边辨认的范数满足 (1)，用 $N+1$ 份同一丛和 $f,t$ 即可。在 $N+1$ 份任意丛时，
$$
         f\wedge+\iota_t:
                  \Lambda^{\rm even}E\longrightarrow
                  \Lambda^{\rm odd}E
$$
是全纯同构，逆为同一公式，因平方为单位。这是后面把高次增广理想转化为有定量界的实际同构所需的消去。
