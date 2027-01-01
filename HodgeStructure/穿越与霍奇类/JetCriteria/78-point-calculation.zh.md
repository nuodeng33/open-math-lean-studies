# 对全部酉特征的检验可定位支撑点

接[第 77 份](./77-abelian-fibre.zh.md)。若已知每个秩一酉扭曲后的信息，可以只用凝聚层算出那个唯一的点。取 $Y,a,G,e,d=2m$ 如前，再设 $e$ 在群环反演下自伴，即 $e^*=e$。写 $\widehat A=\operatorname{Pic}^0(A)$，$\mathcal P$ 为归一化庞加莱线丛。每个 $L\in\widehat A$ 有对应的酉局部系统 $\mathcal L$。假设

$$
\sum_i\dim_\mathbb C eH^i(Y,a^*\mathcal L)=1
\quad\text{对所有 }L\in\widehat A,
$$

且平凡特征贡献在中次。则

$$
 e\,Ra_*\Omega_Y^i\simeq
 \begin{cases}
 \mathbb C_c[-m]& i=m,\\
 0&i\ne m ,
 \end{cases}
\qquad
\mathcal P_c=
\det\mathbf R\Phi_{\mathcal P}
 \Big(\sum_i(-1)^i[e\,Ra_*\Omega_Y^i]\Big). \tag{1}
$$

这里 $\mathbb C_c$ 指该点的剩余域层，$\mathcal P_c$ 是 $\mathcal P$ 在 $\{c\}\times\widehat A$ 的限制。行列式的输入在 $K_0(A)$ 中取交错和，输出在 $\operatorname{Pic}(\widehat A)$ 中。符号按此方向固定。

证明。酉平坦线丛的 Hodge 分解把总维数写成各 $eH^q(Y,\Omega_Y^i\otimes a^*L)$ 维数之和。可取群不变 Kähler 度量，由平坦酉联络的 Kähler 恒等式直接得到这一分解。每项维数上半连续，总和恒为一，所以全都局部常数。平凡特征处仅 $(m,m)$ 非零，由连通性处处如此。

$\mathbf R\Phi_{\mathcal P}(eRa_*\Omega^i_Y)$ 的导出纤维由投影公式和基变换正是上述凝聚层上同调。完美复形在每点有极小自由表示，故 $i\ne m$ 时变换为零，$i=m$ 时为线丛 $M[-m]$。楔积及沿 $Y$ 的迹给出

$$
M\otimes[-1]^*M\longrightarrow\mathcal O_{\widehat A}.
$$

群环自伴保证各纤维上的 Serre 对偶在该项上仍完美，所以这就是平凡化。反演在二阶整上同调上为一，故 $2c_1(M)=0$。复环面整上同调无挠，遂 $M\in\operatorname{Pic}^0(\widehat A)$，存在唯一 $c$ 满足 $M=\mathcal P_c$。由于 $\mathbf R\Phi_{\mathcal P}(\mathbb C_c)=\mathcal P_c$，[Mukai 反演，Pareschi 定理 1.11](https://www.math.stonybrook.edu/~cschnell/pdf/references/Pareschi.pdf#page=9) 证明第一式。第二式的符号为 $(-1)^m(-1)^m=1$。

在 $A-\{c\}$ 上所有这些直像都为零。因此用开原像上的普通代数德拉姆复形，先取每项的凝聚层上同调再取 $e$，全零，故整条线有此支撑。开簇上并未用任何 Hodge 到德拉姆首项退化的假设。这也说明此处的点与第 77 份的点相同。
