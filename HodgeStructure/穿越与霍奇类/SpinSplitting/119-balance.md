# 119　超全纯族中，每个直和分块的双向一次代价必相等

X 是一张具有超 Kähler 度量的 K3，A 为平坦超 Kähler 环面，也可只用平坦四元数空间的一个开球。设 E 是 $X\times A$ 上一份在指定复结构 I 下全纯的向量丛，其 Chern 联络的去迹曲率对同步诱导的每枚复结构都是 $(1,1)$。这就是这里的射影超全纯假设。可选择行列式的度量使之沿每一份 X 切片为标量 Hermite–Einstein。下述结论依赖的是去迹部分。特别地，每一份 X 切片都是同斜率稳定丛的直和。

在 $a\in A$ 选任意平行正交分解 $E_a=F\oplus G$，令 P 为 F 上的投影。取 $z\in T^{1,0}_a A$，记 Kodaira–Spencer 类的两个非对角块为
$$
      D(z)\in\operatorname{Ext}^1_X(F,G),\qquad
      D'(z)\in\operatorname{Ext}^1_X(G,F).
$$

**结论。** 用同一度量取调和代表，二者满足
$$
 \begin{aligned}
       \|D(z)\|_{L^2}^2&=\|D'(z)\|_{L^2}^2,\\
       K_P:=\ker D&=\ker D' .
 \end{aligned}
$$
而且 $K_P$ 是四元数子空间。上式对应两边可能是许多项的直和。分量之间只保证切开整个分块时的能量和相同，未预设任意一对的能量相同。

## 一　混合曲率及反线性作用

令 $\mathcal F$ 为去迹曲率。两个非对角块由 $\mathcal F(z,\bar w)$ 的相应分量给出，其中 $w\in T^{1,0}X$。这由沿 z 对切片的 $\bar\partial$ 算子微分可见，改变局部平凡化只差一次上边界。使用去迹部分不会改变非对角块。

这些 $(0,1)$ 形式在 X 上调和。确实 Bianchi 与 $(0,2)$ 部为零给 $\bar\partial$ 闭。取 X 的酉法标架 $w_j$，沿 $w_j$ 微分并对 $\bar w_j$ 缩并，由 Bianchi 可换成沿 z 微分 $\sum_j\mathcal F(w_j,\bar w_j)$。该和在每张切片为零，因为 X 上的去迹曲率在所有诱导结构下都保持型，从而反自对偶。得到 $\bar\partial^*$ 为零。投影 P 平行，故各个分块也调和。

固定与 I 反交换的 J。记 $jz=J\bar z$，并对每个同态值 $(0,1)$ 形式定义
$$
          \mathfrak j\alpha(\bar w)=\alpha(Jw)^\dagger .
$$
两者均为反线性、平方负一。由曲率的酉性和 J 型，
$$
   \mathcal F(J\bar z,\bar w)
       =-\mathcal F(\bar z,J\bar w)=\mathcal F(z,Jw)^\dagger .
$$
因而在调和代表上
$$
         D(jz)=\mathfrak j D'(z),\qquad
         D'(jz)=\mathfrak j D(z).
$$

## 二　二阶可积性给出逐方向取等

族 E 已经存在，所以一次类沿每条直线的 Yoneda 平方为零。把局部的一阶 $\bar\partial$ 变分代入可积方程即可，二次项的 $\bar\partial$ 抵消该平方。对两个方向 z、y 极化，取 F 对角块再取迹，纯 F 端态块的贡献由一次形式的反交换性消失。得到
$$
    \operatorname{tr}\big(D'(z)\wedge D(y)+D'(y)\wedge D(z)\big)=0
                          \quad\text{于 }H^{0,2}(X).
$$
这里写调和代表的乘积，它们的乘积本身不要求调和。

取 $y=jz$。把上式乘 X 的全纯辛式积分。对任意同态值一次形式 $\alpha$，$\operatorname{tr}(\alpha\wedge\mathfrak j\alpha)$ 乘同一全纯辛式所得积分是 $\|\alpha\|^2$ 的同一非零常数倍。确实用 $w_2=J\bar w_1$ 的酉标架，若 $\alpha(\bar w_1)=B,\ \alpha(\bar w_2)=C$，则 $\mathfrak j\alpha$ 的两项为 $C^\dagger,-B^\dagger$，外乘取迹是 $-\operatorname{tr}(BB^\dagger+CC^\dagger)$。故等式化为
$$
                       \|D'(z)\|^2-\|D(z)\|^2=0 .
$$
两核相同，再用第一节的反线性公式即得其四元数性。

## 三　维数和图的含义

若 F、G 在分解中没有共同的同构因子，双向 Hom 均为零，故由 Mukai 配对及 Serre 对偶，
$$
    \operatorname{codim}_{\mathbb C}K_P
        =\operatorname{rank}_{\mathbb C}D
        \le \dim\operatorname{Ext}^1_X(F,G)
        =(v(F),v(G)).
$$
左侧为偶数。这里控制的是两边同时消失的余维，只用一边的维数即可。

对于多块分解，给从 i 到 j 的有向边赋值为相应调和块的范数平方。在每个顶点，向外的总量和向内的总量相同。任意截断的两向总量也相同。故删去零边后，每个无向连通分量已强连通。否则将其中的强连通分量缩成有向无环图，可找一个有出边而无入边的源，与该切开的总量相等矛盾。

[下一份](./120-affine.md)进一步证明，中央投影的一次核在原来的平坦坐标中就给出了精确延拓区域。这个额外结论要用到双向零次同态消失。
