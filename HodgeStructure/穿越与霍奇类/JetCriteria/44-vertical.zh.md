# 低维嵌入误差不能单独产生横向加厚的信号

沿用[第 43 份](./43-transfer.zh.md)及其 (2)。所有局部环都先局部化到 $Z$ 的一般点 $\eta$。在 $U$ 的 $k+1$ 维不可约分量中，只看经过该点的分量。包含于 $B$ 者称为竖直分量，其余称为横向分量。设 $b$ 是非负整数，在每个竖直分量的一般点，$f^b$ 杀掉该处的 $\mathcal O_U$。例如可取这些一般 Artin 环的最大长度。若无竖直分量，取 $b=0$。

**结论。** 若 $t=m-1-2b\ge1$，则至少有一份横向分量。更精确地，若 $g$ 在所有横向分量的一般点连同重数杀掉 $\mathcal O_U$，则
$$
                         g|_{Z_t,\eta}=0 .
 \tag{1}
$$
因此若横向分量只有一份 $W$ 且其一般点约化，就有 $Z_t\subset W$，包括概形结构。

## 1　计算限制引入的核

令 $Q=Li^*\mathcal O_U$，$P=\mathcal O_{Z_{m-1}}$，取三角
$$
                 Q\xrightarrow{\rho}P\to C\to Q[1].
$$
$\rho$ 在第零次上同调满射，故 $C$ 的上同调只在次数 $\le-1$，且
$$
       \mathcal H^{-1}(C)=
       J=\ker(\mathcal O_{U\cap H}\twoheadrightarrow P)
$$
由长正合列直接计算。更低次允许有 Tor。所有上同调层在 $H$ 上支撑余维至少 $q-1$。由第 43 份式 (4) 的临界次数情形，
$$
       \operatorname{Hom}_H(C,A_H[q])=
                    \operatorname{Ext}^{q-1}_H(J,A_H).
$$
此处在 $\eta$ 处计算。$J$ 的余维 $q-1$ 支撑只能在竖直分量上，因此 $f^b J$ 的支撑余维至少为 $q$。经此像层分解乘法可见，$f^b$ 杀掉上面整个群。由三角，它也杀掉
$$
 \ker\left[
 \operatorname{Hom}_H(P,A_H[q])
      \xrightarrow{\rho^*}
 \operatorname{Hom}_H(Q,A_H[q])
 \right].
 \tag{2}
$$
特别即使 $Q$ 并非普通限制，也只损失 $b$ 阶。

## 2　两次消去竖直项

取题设中这样的 $g$。$g f^b$ 在 $U$ 的所有 $k+1$ 维分量的一般点杀掉 $\mathcal O_U$。由第 43 份第 3 节，$gf^b\theta=0$。将此等式沿 $i$ 拉回，再用该篇式 (3)，得
$$
                   (g f^b\Theta_m)\circ\rho=0 .
$$
由 (2) 再乘一次 $f^b$，有 $g f^{2b}\Theta_m=0$。应用第 43 份式 (1) 得
$$
                  g f^{2b}=0\quad\text{于 }
                  \mathcal O_{Z_{m-1},\eta}.
$$
这个局部 Artin 环是沿 $f$ 单参数截断到 $m-1$ 的正则曲线局部环商，故得到 (1)。

没有横向分量时取 $g=1$ 即矛盾。若唯一横向分量 $W$ 在 $U$ 的一般点约化，取 $g$ 遍历其消去理想得 $Z_t\subset W$ 在泛点成立。$Z_t$ 为局部完全交、支撑不可约且无嵌入关联点，故整体成立。
