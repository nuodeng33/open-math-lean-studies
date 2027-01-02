# 627　用整球的一个势把全部对数损失除掉

用 [第 626 页](./626-pole-gap.zh.md) 的截面表。保留 $\rho=(1+|z|^2)^{1/2}$，$dd^c=\mathrm i\partial\bar\partial,\ \omega=dd^c\log\rho$。$\omega$ 延至固定光滑紧化，故 $\int_U\omega^N<\infty$，$N=\dim U$。取 $p=21$，$k=N-p>0$。对每一份末档 $m$，用 [第 614 页第一节](./614-pole-limit.zh.md) 的随机退化循环 $Z_m$，其类恰为 $D\delta$。它只需定义在 $U_{\sqrt{R_m}}$。

## 一　比较时替换外圈的势

对任意 $j\le m$，仍记
$$
        A_j=T_{j,m}^{-1}S_m,\qquad \phi_j=\log\|\Lambda^r A_j\|^2 .
$$
范数平方为全部极大子式的平方模和。由第 626 页 (1)，$\phi_j$ 是整张 $U_{\sqrt{R_j}}$ 上的光滑 plurisubharmonic 函数且
$$
                         |\phi_j|\le C K_j\log R_j.
$$
这里用到了固定秩 $r$，不要求环境行列数固定。第 614 页的 Segre 分解与平均公式给
$$
        \mathbf E\int_{Z_m\cap U_b}\omega^k
           \ \le C'\int_{U_b}(dd^c\phi_j)^p\wedge\omega^k ,
                    \qquad 1<b<\sqrt{R_j}.                                \tag{1}
$$
从光滑紧支截断递增取极限可用于开球积分。

设 $b=R_j^{1/4}$。取
$$
              \psi= 32(C+1)K_j\bigl(\log\rho-\tfrac38\log R_j\bigr).
$$
在 $U_b$ 内严格低于 $\phi_j-1$，在 $\rho\ge R_j^{7/16}$ 且 $\rho<\sqrt{R_j}$ 时严格高于 $\phi_j+1$。用光滑凸正则最大值把两份势合成 $\Phi$：具体将 $\max(0,t)$ 与支撑在 $(-1/2,1/2)$ 的偶光滑概率密度作卷积，记作 $h(t)$，置 $\Phi=\psi+h(\phi_j-\psi)$。因 $0\le h'\le1,\ h''\ge0$，$\Phi$ 仍为 plurisubharmonic，内圈恰为 $\phi_j$，外圈恰为 $\psi$，后者可延到整个 $U$。

因此
$$
  \int_{U_b}(dd^c\phi_j)^p\wedge\omega^k
    \le\int_U(dd^c\Phi)^p\wedge\omega^k
    =\int_U(dd^c\psi)^p\wedge\omega^k
    \le C'' K_j^p.                                                        \tag{2}
$$
中间等号只用 $\Phi-\psi$ 紧支及两边闭，将幂差展开后逐项积分为零。这里若只在固定倍数的环带内局部作分部积分，会留下 $(\log R_j)^p$。整球势给出的是 $K_j^p$。

## 二　该积分就是欧氏归一量

对任一内闭的有效 $k$ 维解析循环 $Z$，在其定义域包含 $\overline U_b$ 时有
$$
         \int_{Z\cap U_b}\omega^k
               =(2 b^2)^{-k}\int_{Z\cap U_b}(dd^c|z|^2)^k .                \tag{3}
$$
先对组成部分逐份解消，在正规半径上用 Stokes 写成边界积分。设 $u=|z|^2$。在边界 $\log\rho=\frac12\log(1+u)$ 取 $d^c$ 后给 $(2b^2)^{-1}d^c u$；取 $dd^c$ 时含 $du$ 的另一项在边界限制为零。故边界积分相差恰为所示倍率。对开球用正规半径从下逼近即可。因 $\sqrt{b^2-1}$ 为实际 Euclidean 半径，右边与归一质量只差固定常数及趋一的半径比幂。

按 (1)–(3) 和 Markov，取一枚实际 $Z_m$ 使所有 $j\le m$ 同时有
$$
                 \int_{Z_m\cap U_{R_j^{1/4}}}\omega^k
                                \le C j^2 K_j^p.                           \tag{4}
$$
用到的常数与 $m$ 和半径跳步宽度无关。再按第 614 页第三节的局部整流紧性、King 定理和紧支检验处理，一份全局有效整解析循环 $Z$ 满足同一 (4)，且 $[Z]=D\delta$。因此当 $R_{j-1}^{1/4}\le b\le R_j^{1/4}$ 时
$$
                         m_b(Z)\le C' j^2 K_j^p .
$$
直接由左侧积分对球的单调性与 (3) 即得，不额外支付相邻半径之比。
