# 全纯陈形式 V　对照用的光滑酉路径可给出精确 Chern–Simons 形式

手证。此页与下一页专为区分酉联络问题与全纯联络问题。
沿 [jets 660–661](../JetCriteria/660-clifford-words.zh.md)
取紧 Kähler \(n\) 维簇的秩 \(2^n\) 旋量丛
\(S=\Lambda^{0,*}T^*X\)，\(\nabla\) 由 Levi-Civita 诱导，
\(c\) 是斜 Hermitian 值 Clifford 一形式，\(F_*=c\wedge c\)。
本处允许光滑度量。给定任意一列实光滑奇次形式 \(\beta_{2a-1}\)。
存在从 \(\nabla\) 出发的一段光滑酉路径，各次 Chern–Simons 形式
恰为给定输入，**不模恰当形式**。这不要求路径上的连接可积。

## 一　包含调和部分

写 \(\mathcal L_{F,a}\) 为
\[
  \tau\longmapsto (i/2\pi)^a\operatorname{Tr}(\tau F^{a-1})/(a-1)! .
\]
用 jets 660 的 \(\mathcal L_{F_*}\) 的逐点右逆 \(R\)，
以及 \(d_\nabla c=0\) 与从 \(\nabla\) 直线走到
\(\nabla+\epsilon^{-1}c\) 的各次 Chern–Simons 形式均为零。
这些是点态与一阶公式，不要求解析性。

对奇次形式表 \(\gamma\) 令 \(U=R\gamma\)，取
\[
 \mathcal F(\epsilon,vU)=(c+vU)\wedge(c+vU)
                    +\epsilon v d_\nabla U+\epsilon^2F_\nabla,\qquad
 P_a(\epsilon,\gamma)=\int_0^1\mathcal L_{\mathcal F(\epsilon,vU),a}(U)\,dv .
\]
与 jets 661 相比，此处先固定路径为 \(v\mapsto\nabla+\epsilon^{-1}(c+vU)\)。
对 \(\epsilon>0\)，该路径给出的实际奇次形式是
\(\epsilon^{1-2a}P_a\)。表 \(P\) 是 \(\epsilon\) 及 \(\gamma\) 一阶喷射的多项式。
重要的是 \(dP\) 同样只含一阶导数。确实
\[
 dP_a=\frac{(i/2\pi)^a}{a!\epsilon}
   \operatorname{Tr}\big(\mathcal F(\epsilon,U)^a-\mathcal F(\epsilon,0)^a\big).
\]
两个零次项分别为零，因为奇形式的偶正次幂在迹内循环一次取负。
故配平分子后，等式延伸到 \(\epsilon=0\)。
另有 \(P(\epsilon,0)=0\)，\(\partial_\gamma P(0,0)=\operatorname{id}\)。

令 \(\Delta=dd^*+d^*d\)，\(\Pi\) 为调和投影。
给定 \(\xi_a=\epsilon^{2a-1}\beta_{2a-1}\)，解
\[
 (\Delta+\Pi)\gamma+(d^*d+\Pi)(P(\epsilon,\gamma)-\gamma-\xi)=0.
 \tag{1}
\]

以上述表达将 \(dP\) 换成一阶式后，
在 \(H^{s+2}_{\rm Sob}\to H^s_{\rm Sob}\) 为光滑映射，整数 \(s>n\)。
\(\epsilon=0,\gamma=0\) 处关于 \(\gamma\) 的导数为 \(\Delta+\Pi\)，
故小 \(\epsilon>0\) 时由隐函数定理有小解，
并由 [III 第二节](./holomorphic-forms-III.zh.md) 的平移法得到光滑性。
那里对 \(\Pi P\) 也仅需把一阶表达按紧支撑换元，
不增加导数。相同论证给固定紧参数上的共同 \(\epsilon\) 与光滑依赖。
若数据实解析，得到关于底坐标和参数实解析的结果。

施 \(d^*\) 于 (1)，得 \(d^*\gamma\) 调和，故为零。于是
\((d^*d+\Pi)(P-\xi)=0\)，由 \(L^2\) 配对知
\(d(P-\xi)=0,\ \Pi(P-\xi)=0\)。
因此第二段的实际 Chern–Simons 形式与输入只差恰当形式，
第一个奇数档已完全相同。取原函数可固定用 de Rham 余微分乘 Green 算子。
下一份用若干基于 \(\nabla\) 的闭路精确补齐，先接这些闭路再走上述两段。
