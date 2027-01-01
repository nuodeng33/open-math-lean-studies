# 469　有两份全纯顶形式时，任意实代表也不能把大次数自图校准

令 $Z$ 为光滑连通复射影簇，$\dim_{\mathbf C}Z=N$，$h^{N,0}(Z)\ge2$。取固定很丰沛 Kähler 形式 $\omega$。设 $F:Z\to Z$ 是光滑映射，有
$$
           F^*[\omega]=k^2[\omega],\qquad
           F^* H^{N,0}(Z)\subset H^{N,0}(Z) ,
$$
$k>0$。以 $\Omega=\omega_1+k^{-2}\omega_2$ 量 $Z^2$。则存在只依赖固定几何的 $c>0$，使 $k$ 充分大时，代表图基本类任意正实倍数 $d$ 的每份有限质量无边实流 $T$ 满足
$$
                  {\bf M}_{\Omega}(T)-T(\Omega^N/N!)\ge c d .                \tag{1}
$$
在 $k^2\omega_1+\omega_2$ 下，即为 $c d k^{2N}$。允许完全改变支撑、参数化和两边的拓扑。无需靶无整曲线。

## 一　用所有顶形式产生同一组局部等式

除以 $d$ 后只看图类，记左边为 $\delta$。只需处理 $\delta\le1$，此时质量有统一上界 $1+2^N\operatorname{vol}(Z)$。因 $\deg F=k^{2N}$，按
$$
              (\alpha,\beta)=\int_Z\mathrm i^{N^2}\alpha\wedge\bar\beta
$$
取正交单位顶形式 $\alpha_1,\alpha_2$。$U=k^{-N}F^*$ 在全纯顶形式空间是酉的，按上同调取唯一全纯代表。令
$$
                A_i=\mathrm{pr}_1^*(U\alpha_i),\qquad
                B_i=k^{-N}\mathrm{pr}_2^*\alpha_i .
$$
这四枚形式的 $\Omega$ 范数有固定上界。按图的同调读数，[468](./468-graph-cost-hermitian.zh.md) 的 $R_T$ 在 $A_i,A_j$、$A_i,B_j$、$B_i,B_j$ 三种输入上均为 $\delta_{ij}$。因此每个 $A_i-B_i$ 的自配对为零。

在第一位置取任一光滑函数 $h$，仍以 $h$ 记拉回。用 468 式 (2) 于 $A_i-B_i,A_j$ 及其共轭对应项，得
$$
  \left|\int_Z h\,\mathrm i^{N^2}U\alpha_i\wedge\overline{U\alpha_j}
             -T(h\,\mathrm i^{N^2} B_i\wedge\bar B_j)\right|
                        \le C\|h\|_\infty\sqrt\delta .                       \tag{2}
$$
第一项可在 $Z$ 上计算，因为 $h$ 乘水平顶形式仍为闭形式，图在第一投影下次数一。

## 二　竖直位置的零积分项消失

对 $i\ne j$ 的 $\mathrm i^{N^2}\alpha_i\wedge\bar\alpha_j$，及两个对角顶形式的差，各取固定原函数 $\gamma$。它们都有零积分。由 $T$ 闭，
$$
   |T(h k^{-2N}\mathrm{pr}_2^*d\gamma)|
         =|T(k^{-2N}dh\wedge\mathrm{pr}_2^*\gamma)|
                     \le C k^{-1}\|dh\|_\infty .                            \tag{3}
$$
最后一步用竖直 $2N-1$ 次形式的 $\Omega$ 范数按 $k^{2N-1}$ 缩放。

以 $dV=\omega^N/N!$ 写
$$
              \mathrm i^{N^2}U\alpha_i\wedge\overline{U\alpha_j}
                               =a_{ij}\,dV .
$$
这些 $a_{ij}$ 的 $C^1$ 范数一致有界，因为 $U$ 在固定有限维全纯形式空间中为酉作用。依次在 (2)、(3) 用 $h=\bar a_{12}$ 和 $h=a_{11}-a_{22}$，得
$$
              \int_Z\big(4|a_{12}|^2+(a_{11}-a_{22})^2\big)dV
                          \le C(\sqrt\delta+k^{-1}) .
$$

然而每点的矩阵 $(a_{ij})$ 至多秩一，因为全纯顶形式的纤维是一条线。故左边恰为 $\int_Z(a_{11}+a_{22})^2dV\ge4/\operatorname{vol}(Z)$。这就给出 (1)。共同基点不会影响论证。这里只需两枚形式，无须典范映射单射或无基点。

## 三　即使取闭锥

有效代数循环的非负实组合超额恒为零。若一份这样的类序列趋近指定图类，则对固定的 $k$，质量等于校准积分而有界，取弱极限仍为无边实流，并由下半连续性保持零超额，违反 (1)。所以图类不在闭有效锥内。更强地，若图类写为两份有效实组合之差，则按 $k^2\omega_1+\omega_2$ 计算的负部质量至少为 $c k^{2N}/2$，因原差流的超额至多是负部质量的两倍。

这即使在图类有带符号代数代表的情形也成立。[461](./461-brody-graphs.zh.md) 在无整曲线而不要求两枚顶形式时给的是单图的全尺度界。这里对所有实代表给出一处尺度的界。二者均没有断言两张图的差类不代数。
