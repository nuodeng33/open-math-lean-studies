# G06a：不同参数的矩阵解之差可以奇异

**否证范围。** [G06](G06-common-kernel.md) 式 (5) 对每个 $\eta>0$ 确定唯一 $L(\eta)\succ0$。仅凭该式，既推不出 $L(\eta)$ 在 Loewner 序下单调，也推不出不同参数的解之差无核。以下是 $p=5/2$、$m=n=2$ 时的严格否证。它不要求两个参数都是某一极值的接触点，**不是 MI-01 的反例**。

## 有理构造与一阶符号

此时 $s=5/4,\ t=5,\ \alpha=4$。取

$$
U=\operatorname{diag}(1,10),\qquad V=10 I_2,\qquad W=\operatorname{diag}(1/100,1),\qquad
L_0=\begin{pmatrix}8/9&7/300\\7/300&7/10000\end{pmatrix}.
$$

固定 $K=L_0W,\ X=U-L_0,\ Y=V-W^*L_0W$，$Z=\left(\begin{smallmatrix}X&K\\K^*&Y\end{smallmatrix}\right)$。顺序主子式判据给出 $L_0,Z\succ0$，$K$ 可逆。因 $U^4=WV^4W^*$，在 $\eta=1$ 有

$$
L_0(X+L_0)^4 L_0=K(Y+K^*L_0^{-1}K)^4K^*.
$$

所以 $L(1)=L_0$。记 $\mathcal P_A(E)=\sum_{j=0}^3 A^j E A^{3-j}$。对 G06 式 (5) 求导，保持 $X,Y,K$ 不变，利用 $L_0^{-1}K=W$，得到

$$
\mathcal J(E)=E U^4 L_0+L_0\mathcal P_U(E)L_0+L_0 U^4 E
+K\mathcal P_V(W^* E W)K^*=KV^4K^*.
$$

因数据实，唯一极小值和它的复共轭相同，所以只需实对称空间。用坐标 $(E_{11},E_{12},E_{22})$，该三阶线性系统系数阵可逆，隐函数定理给 $E=L'(1)$。用 Cramer 法则直接计算，

$$
\det E=-\frac{135192445780169257194968750}{401391492270670067558722266919761}<0.
$$

[有理复现脚本](check_g06a.py) 用 Python 3.10+ 标准库逐项核验正定性、可逆性、原式、一阶方程和上述负号：从仓库根目录执行 `python3 -I MI01/check_g06a.py`。不需数值微分和浮点谱分解。

## 从不定导数到不同参数的公共方向

故在充分小的 $\delta>0$ 下 $L(1+\delta)-L(1)$ 有负特征值。另一方面，G06 中 $\Phi_\eta$ 连续、严格凸且在任一紧参数区间 $(0,\infty)$ 内一致强制有界子水平集，故极小点 $L(\eta)$ 连续。更明确地，在任意 $0<a\le\eta\le b$ 上，用 $I$ 作比较给统一子水平界；G06 的两端发散估计将极小值限制在同一个正定紧集中。任取收敛参数列，每个极小点子列极限都是极限参数的唯一极小点。

当 $\eta\to\infty$，以 $\eta^{1/10}I$ 代入 $\Phi_\eta$ 并除以 $\eta$，得

$$
\operatorname{tr}Y^5
\le \operatorname{tr}(Y+K^*L(\eta)^{-1}K)^5
\le \eta^{-1}\Phi_\eta(\eta^{1/10}I)
\longrightarrow \operatorname{tr}Y^5.
$$

而凸迹幂的切平面下界为

$$
\operatorname{tr}(Y+K^*L^{-1}K)^5-\operatorname{tr}Y^5
\ge 5\operatorname{tr}Y^4K^*L^{-1}K
\ge 5\lambda_{\min}(Y)^4\lambda_{\min}(KK^*)\operatorname{tr}L^{-1}.
$$

故 $\lambda_{\min}(L(\eta))\to\infty$。由最小特征值的连续性，有 $\eta_*>1$ 使 $\lambda_{\min}(L(\eta_*)-L(1))=0$。这比仅否定严格单调更直接地击中了用参数差排除公共核的尝试。

**改道条件。** 这组 $Z$ 本身正定，若真有 $Q=\gamma Z^\alpha$ 就不能含有非零公共核。后续必须合入该一致性、相同 $H$ 的两条接触范数或 G06 式 (6)，不可把一般隐式方程与原极值方程混为一谈。这里没有排除带完整约束的正定性定理。
