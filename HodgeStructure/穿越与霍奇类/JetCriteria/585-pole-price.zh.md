# 585　整二次类在大球上的解析实现及反向下界

用 [第 583 页](./583-pole-line.zh.md) 的嵌入。若 $1\le p<n,\ k=n-p$，$v_1,\ldots,v_p$ 是任意整二次类，则 $U_R$ 上有有效解析 $k$ 维循环 $Z_R$，使
$$
             [Z_R]=(v_1\cdots v_p)|_{U_R},\qquad
 \frac{\operatorname{Vol}_{2k}(Z_R)}{R^{2k}}
       \le C\prod_{i=1}^p (1+\|v_i\|+R\|v_i^{0,2}\|).                      \tag{1}
$$
左侧类用普通上同调对偶 Borel–Moore 同调。可由横截的全纯截面实现。允许空零集。$R\ge2$，上界常数与每次另选的整类无关。

## 一　平均后选定一份实际循环

对每个 $v_i$ 取 [第 584 页](./584-pole-sections.zh.md) 的有限组全纯截面，在系数球面上独立等概率取单位向量作线性组合。因每组处处生成，几乎所有组合的共同零点在 $U_R$ 上横截。可先看参数和底的关联，参数给满法向，再用 Sard。由 Euler 类的定义给出规定上同调类。每枚随机除子平均后是射影空间 Fubini–Study 形式的拉回 $\Theta_i$，归一化为线的面积一。在全纯标架中，势函数为各截面坐标函数模方和的对数，形式取 $P/(2\pi)$。这由 Poincaré–Lelong 和系数酉不变性直接给出，单位球面上一坐标的对数模可积。逐个条件化到已切出的光滑交上，独立性给出平均积分公式
$$
        \mathbf E\,\operatorname{Vol}_{2k}(Z_R)
                 =\int_{U_R}\Theta_1\cdots\Theta_p\,
                                  \frac{\omega_{\rm eucl}^k}{k!}.
$$
先取非负紧支截断再单调取极限亦同。

在 $\rho\asymp r$ 的任一缩放盒，由前两页，$\Theta_i$ 有绝对值至多
$$
                C(1+\|v_i\|+r\|v_i^{0,2}\|+\log(2R/r))
$$
的局部势。适当缩小各盒，Chern–Levine–Nirenberg 的估计给该盒上积分至多是这些界的乘积再乘 $Cr^{2k}$。具体地，先用单位度量的 $Cr^2$ 倍控制每份欧氏形式，再逐个把 $P$ 移到紧支截断上，利用其 Hessian 有界和其余形式的闭性、正性。每一层的盒数统一有界。取 $r=2^{-j}R$ 直到固定紧部，求和时只多出 $\sum_{j\ge0}2^{-2kj}(1+j)^p<\infty$，这就用到 $k>0$。选一份实际横截零点即得 (1)。

## 二　单除子的下界

令 $W\subset H^2(X,\mathbf R)$ 为 $L$ 的本原部分，即 $\int_X v\,\omega^{n-1}=0$。若有效解析除子 $Z$ 的类在 $U_R$ 上来自 $v\in W$，则对充分大 $R$，
$$
          \|v\|+R\|v^{0,2}\|
                           \le C\,\operatorname{Vol}_{2n-2}(Z)/R^{2n-2}.       \tag{2}
$$
有理或实系数在下界均可。以 $m$ 记右侧去掉常数后的量。由球内单调公式，对任一固定紧部的质量至多 $Cm$。$W$ 限制到 $U$ 单射，因为 $H^2(X)\to H^2(U)$ 的核只由 $D$ 生成，这里 $D$ 丰沛且连通。用固定有限份紧支对偶类检出 $W$，即得 $\|v\|\le Cm$。球半径为 $\sqrt{R^2-1}$，与 $R$ 一致可比。

另取闭的光滑 $(n,n-2)$ 型形式 $\theta$。它在 $D$ 上为零。沿固定光滑管邻域的法线缩回，存在 $\lambda$ 使 $d\lambda=\theta$ 且 $|\lambda|_\omega\le C_\theta/\rho$，即标准径向同伦公式。令 $\chi=1$ 于 $\rho\ge 3R/4$，在 $\rho\le R/2$ 为零，$|d\chi|_\Omega\le C$。于是
$$
                \alpha_R=\theta-d(\chi\lambda)
$$
支撑在 $U_R$ 内，沿 $X$ 延零与 $\theta$ 同类。故
$$
         \int_X v\,\theta=\int_Z\alpha_R=-\int_Z d\chi\wedge\lambda .
$$
最后用 $\theta$ 在复除子上恒零。外环带上右侧被积形式的 $\Omega$ 范数至多 $C_\theta/R$。又 $\omega_{\rm eucl}\ge c\rho^2\Omega$，由 $P\rho^2=2\rho^2(\omega+2\mathrm i\partial\log\rho\wedge\bar\partial\log\rho)$ 直接得到。故绝对值至多 $C_\theta m/R$。让 $\theta$ 遍历 $H^{n,n-2}(X)$ 的固定基代表，即得 (2)。

对 $v$ 来自固定整格且本原非零的情形，(2) 连同 (1) 精确确定上、下同阶价格。若 $Z$ 在 $U_R$ 的类并不来自 $X$，把它与紧支提升配对会多出边界读数；这里没有无条件删掉该读数。
