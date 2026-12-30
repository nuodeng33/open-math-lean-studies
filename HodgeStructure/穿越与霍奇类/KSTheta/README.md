# 方格椭圆曲面上的两个秩二扩张

对应第 611 份第一节。这里用一组可直接计算的乘子，在 Lean 中构造两条路线的起始丛。入口为 `KSSeed.seeds` 和 `KSSeed.rankTwo`，分别见 `KSFullThetaEnd.lean`、`KSFullThetaAll.lean`。

## 1. 从整函数得到非分裂扩张

用 $E=\mathbb C/(\mathbb Z+\mathrm i\mathbb Z)$ 和坐标 $(u,v)\in\mathbb C^2$。取
$$
 \theta(z)=\sum_{n\in\mathbb Z}\exp(-\pi n^2+2\pi\mathrm i n z),\qquad
 \Phi_n(z)=\exp\bigl(-\pi\mathrm i(n^2\mathrm i+2nz)\bigr).
$$
此处 $\theta$ 是 Jacobi 函数，极化另记为 $H=\operatorname{diag}(1,2)$。取有向有限和 $S_n(z)=\sum_{0\le r<n}\Phi_r(z)$，负整数时用 $-\sum_{n\le r<0}\Phi_r(z)$。位移 $a=(a_1+m\mathrm i,a_2+n\mathrm i)$ 的转移矩阵为
$$
 T_a(u,v)=
 \begin{pmatrix}
 1 & \theta(u) S_n(v)\\
 0 & \Phi_n(v)/\Phi_m(u)
 \end{pmatrix}.
$$
整数 $a_1,a_2$ 不出现在右端。由 Jacobi 平移公式和有限和的拼接等式，
$T_{a+b}(z)=T_a(z+b)T_b(z)$。左侧子线为平凡线，右商乘子记作 $N_a$。在方格的标准开集上用各局部提升之差读出整数格坐标，把 $T$ 降成 Mathlib 的秩二复向量丛，并验证解析级别的过渡函数正则性。对称性也可以直接验证，取
$$
 J(u)=\begin{pmatrix}1&\theta(u)\\0&-1\end{pmatrix}.
$$
它给出 $J(-u)J(u)=1$ 和 $J(u+a_1+m\mathrm i)T_a(z)=T_{-a}(-z)J(u)$。这里用到 $S_{-n}(-v)+\Phi_n(v)+S_n(v)=1$。

非分裂由单位方形围道积分检出。若存在右逆 $(f,1)$，则对固定的 $u$ 必有
$$
 f(v+1)=f(v),\qquad \Phi_1(v)f(v+\mathrm i)=f(v)+\theta(u).
$$
令 $g=\theta f$。单位方形左右竖边的积分抵消，另两边之差给出 $\theta(u)\int_0^1\theta(x)\,dx=0$。逐项积分的支配界为 $\exp(-\pi n^2)$，从而积分恰为 $1$，取 $\theta(u)\ne 0$ 矛盾。由此也可排除任意有限指数子格上的右逆。事实上若子格包含 $k$ 倍全格，则对修正过的虚平移及实平移各作一次长度 $k$ 的求和，即在原格上得到常数项 $k^2\theta(u)$ 的相同方程。

## 2. 从覆盖的等变矩阵到真正的全纯自同态

若整函数 $f$ 满足 $f(v+k)=f(v)$ 及 $\Phi_k(v)f(v+k\mathrm i)=f(v)$，则 $\theta f$ 双周期有界，故为常数。因 $\theta((1+\mathrm i)/2)=0$，常数为零。再用解析恒等定理得 $f=0$。依次考察自同态矩阵的左下项、两个对角项、右上项，得到左下项为零，两个对角项常值，且上述有限格求和迫使对角项相同，最后右上项亦为零。`simpleOnFiniteCover` 和 `noFiniteSplitting` 在任意有限指数子格的等变函数模型上证明这两条结论。

对任意保持格并有有限指数像的可逆复线性映射，结论继续成立。`scalarSections` 还把 Mathlib 的端同态丛上的全纯截面直接列入量词。它先从 Hom 丛的流形坐标取得局部解析性，再把每个提升点和自身商图的基准提升相减得到格位移。局部换图时位移差由格的加法唯一确定，因而恢复的整个矩阵函数解析且具备所需等变性。最后把标量结论降回每一纤维。这一步没有预设全纯截面在覆盖上满足什么方程。

## 3. 两个核与实际等源

取 $b=1,\mathrm i$，先作 $(u,v)=(\bar b x,\bar b x+y)$。由
$$
 |v|^2-|u|^2=\bar x b y+\bar y\bar b x+|y|^2
$$
可读出与乘子对应的 Hermite 矩阵 $D_b$。经 $\lambda(x,y)=((2+2\mathrm i)x,2y)$ 后，变换矩阵为 $2K_b$，其中
$$
 K_b=\begin{pmatrix}0&(2-2\mathrm i)b\\(2+2\mathrm i)\bar b&2\end{pmatrix}.
$$
记 $L(x,y)=((1+\mathrm i)\bar b x,(1+\mathrm i)\bar b x+y)$。先施 $\lambda$ 再换元，恰等于 $2L$，包括两张整格表的作用。由于 $\Phi_{2n}(2z)=\Phi_n(z)^4$，在 $(2L)^*T$ 上乘 $(L^*N)^{-2}$ 后行列式恒为一，子线与商线的乘子分别为 $(L^*N)^{-2}$ 与 $(L^*N)^2$。上述简单性、非分裂、反演公式对这份扭转也成立。交数的矩阵计算给出
$$
 2\det D_b=-2,\quad \det(D_b+H)-\det D_b-\det H=1,\quad
 \lambda^\dagger H\lambda=8I,\quad 2\det K_b=-16.
$$

`actualIsogeny` 与 `lambdaOnCover` 把实四维环面等源和上述复公式逐点辨认。`labels` 直接给出核与 $\operatorname{Fin}(4)\times\operatorname{Fin}(2)^3$ 的双射。它把整数格点 $(r,s,t,u)$ 送到 $(r-s\bmod4,s\bmod2,t\bmod2,u\bmod2)$，两个格点同标号当且仅当差在 $\lambda$ 的格像中。因此核的阶数 $32$ 也直接在商面上成立。

## 4. 边界与复核

本包证明扩张乘子、解析向量丛及其全纯简单性，交数按 Hermite 行列式归一化作矩阵计算。乘子到代数线丛及几何交数的辨认、所有相干子层的斜率稳定性、反自对偶联络存在性、导出范畴中的推前、代数循环和一般霍奇猜想均未在此证明。

在本目录运行

```text
python verify.py --packages <Mathlib 的 .lake/packages 目录>
```

依赖同级目录 `Nine`、`KSFull`、`KSSpectral`、`KSMotion`、`KSEnergy` 与 `KSTorus` 前九个模块。使用 Lean 4.37.1 的 `-j1 --trust=0 -DwarningAsError=true` 干净编译 129 个本地模块。验证器核对 177 个定理和 13 个定义或实例的公理，检查 155 条真实依赖路径及导入闭包，并调用 `leanchecker --fresh KSFullThetaAudit`。路径观察器单独运行，可读指定的两个向量丛定义、两个正则性实例和 `labels` 的构造体。
