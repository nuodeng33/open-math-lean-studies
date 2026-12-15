# U47a：固定指数的行长比下限

**推论。** 固定 $2<p<3$。允许任意有限行尺寸、列数和列宽。[U47](U47-unbalanced-window.md) 的三独立标量射线严格全局极值，以及该处包括的 [U07](U07-two-column-curvature.md) 的 $g=0$ 两列极值，均必须满足
$$
 \frac{|S_{11}-S_{22}|}{\operatorname{tr} S}\ \ge\ \epsilon_p>0 .
$$
这里 $S=VV^T$，$V=C_p(T)$。$\epsilon_p$ 不再需要预设标量谱比。经典推导，未 Lean。

**证明。** 反设有上述严格极值序列使左侧趋零。记 $d=\lambda_{\min}(S)/\lambda_{\max}(S)$，沿子列可设 $d$ 收敛。每项 $0<d<1$，且 $S_{12}>0$。

* 若极限是一，则两行长度比趋一，并且 $S_{12}\le(\lambda_{\max}(S)-\lambda_{\min}(S))/2$，行余弦趋零；违背 [L08j](L08j-all-orthogonal.md) 的定权上界取 $V=C_p(T)$（该文高指数记作 $q$）。
* 若极限是零，$S/\operatorname{tr}S$ 趋于各项均为 $1/2$ 的矩阵，首左单位奇异向量取正后趋 $(1,1)^T/\sqrt2$，次、首奇异值之比为 $\sqrt d\to0$。违背 [L09b A](L09b-spectral-neighborhood.md)，同样取实际块范数表并作齐次归一化。
* 余下情形 $d$ 落在 $(0,1)$ 的紧子集，$B=S^{1/\kappa}$ 的小大谱比 $d^{1/\kappa}$ 亦然。U47 (1) 的左端正是本稿左端乘 $(1+d)/(1-d)$，仍趋零，矛盾。

只处理上述严格全局极值，不是一般两列或任意给定近等长输入的比较；也未声称 $\epsilon_p$ 在 $p$ 趋端点时统一。
