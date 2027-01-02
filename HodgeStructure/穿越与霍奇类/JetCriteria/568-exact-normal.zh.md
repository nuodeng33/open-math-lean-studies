# 568　加入一次喷射后，法向导数同时分开全部标架方向

沿[第 566 页](./566-exact-intro.zh.md)，取 $\delta=k^{-1/2}$。记某个随 $k$ 变化的张量为 $O_*(\delta^u)$，表示任一预先固定的有限阶 $j$ 有 $|\nabla^j|\le C_j\delta^{u-j}$，各张量按固定背景及 $L^k$ 的张幂 Chern 联络取导。只需保留至三阶。相互张乘、收缩与逆矩阵在秩固定且逆有统一界时按缩放的 Leibniz 规则使用。正 Hermitian 算子的逆平方根在一致正的紧区间上也有相同逐阶估计。

## 一　一份全纯标量表

在移动曲线第七份的峰值列中，每个中心 $y$ 额外放 $n$ 枚列
$$
       s_{y,k,0}=s_y^k,\qquad
       s_{y,k,j}=\sqrt k\,s_y^{k-1} t_{y,j}\quad(1\le j\le n).
$$
$s_y$ 为 $L$ 由射影嵌入给出的单位峰，$t_{y,j}$ 取相应于 $T_yX$ 上酉正交基的射影线性坐标，使之在 $y$ 为零、一阶为该组余基，按固定 Fubini–Study 标度取值。选择可逐点独立。$s_y,t_{y,j}$ 及任意固定阶导数均有界。仍有
$$
          |\nabla^h s_{y,k,j}(x)|
                   \le C_h\delta^{-h}\exp(-c\,d(x,y)^2/\delta^2).       \tag{1}
$$
确实首导 $\nabla s_y$ 在 $y$ 为零，多重求导中每枚一次击中贡献 $O(kd(x,y))$，每批重击只需 $O(k)$。新增线性项的零阶也由 $\delta^{-1}d(x,y)$ 吸入高斯。

取间距 $\delta$ 的极大点集，照原法分 $h_0$ 种固定颜色，同色间距至少 $D_*\delta$，$D_*$ 为充分大常数。取每色每个 $j$ 的同色列和，整张全纯表记为 $u$。其在任一点的值行及全部缩放 $(1,0)$ 导数行
$$
                            (u,\delta\nabla' u)                         \tag{2}
$$
有统一正的最小奇异值和统一上界。取最近中心 $y$ 即可。单看该中心的 $n+1$ 列，首枚范数有正下界，后 $n$ 枚与首枚的比为 $\sqrt k\,t_{y,j}/s_y$。用首枚消去其余列的值，后 $n$ 列的导数块乘 $\delta$ 后恰是首枚乘 $d(t_{y,j}/s_y)$，统一可逆。消列系数有界。同行其它中心的贡献由 (1) 及壳层计数对大 $D_*$ 一致任意小。上界也由同一求和给出，且 $u=O_*(1)$。

令 $\rho=uu^\dagger$，$j_k=u^\dagger/\sqrt\rho$，其中伴随对固定张幂度量取。$j_k$ 为到平凡丛的等距嵌入，记
$$
                     \nabla_k=j_k^\dagger d j_k .
$$
这是 $u$ 所给的商度量 Chern 联络经酉识别搬到固定张幂度量，对应识别为从固定度量向商度量乘 $\sqrt\rho$。此同构未被当成全纯。$j_k$ 诱导的商空间映射全纯。$(1-j_kj_k^\dagger)\nabla' j_k=0$；由 (2)，$(1-j_kj_k^\dagger)\delta\nabla'' j_k$ 在 $(0,1)$ 切向上统一有正下界。等价地，标量表的 Fubini–Study 拉回在 $ck\omega_X$ 与 $Ck\omega_X$ 之间。

## 二　固定丛上沿标量表放入所有方向

按第 567 页第一节，把 $(V,D)$ 等距嵌入固定平凡 $\mathbf C^t$，使 $D$ 为诱导联络，记投影为 $\Pi$。照第 563 页在每个颜色及每个 $j$ 上取
$$
              A_{a,j}(x)=\sum_{y\in S_a}s_{y,k,j}(x)\Pi_x\Pi_y
                    :\mathbf C^t\to V_x\otimes L_x^k .
$$
记总表为 $A$，$D_0$ 为用固定张幂度量的 $V\otimes L^k$ 联络。由 (1) 和第 563 页第二节的两点相消，
$$
 \begin{aligned}
      A-u\otimes\Pi &= O_*(\delta),\qquad D_0'' A=O_*(\delta),\\
              R=AA^\dagger &=\rho\,1+O_*(\delta^2),\\
        (D_0 A)A^\dagger &=(\nabla u)u^\dagger\,1+O_*(\delta).
 \end{aligned}
$$
这里 $D_0 A$ 表 Hom 丛导数。任意多取一次缩放导数，峰值的损失由 $\delta$ 抵消，两个投影差的二阶小量经 $j$ 次导数仍由 $C_j\delta^{2-j}$ 控制，因固定投影在所有阶均光滑有界。$D_0''A$ 单点小量仍由 $\Pi(d\Pi)\Pi=0$。因此这些式含有所需的导数界。

置 $J=A^\dagger R^{-1/2}$，这是等距嵌入，$\pi_\perp=1-JJ^\dagger$。以 $\mathcal D=D\otimes1+1\otimes\nabla_k$ 为目标联络，则有
$$
                   J^\dagger d J=\mathcal D+B,\qquad B=O_*(\delta).      \tag{3}
$$
确实在 $A$ 给出的商识别下，相对 $D_0$ 的误差为 $-(D_0 A)A^\dagger R^{-1}$。再按 $R^{1/2}$ 搬到酉识别，得到
$$
       -R^{-1/2}(D_0 A)A^\dagger R^{-1/2}+R^{-1/2}D_0(R^{1/2}).
$$
把 $R$ 换成 $\rho\,1$、$(D_0 A)A^\dagger$ 换成上式首项，恰是 $\mathcal D-D_0$，故得 (3)。$D_0$ 与 $\mathcal D$ 差标量且为 $O_*(\delta^{-1})$，所以算 $O_*$ 阶时可相互替换。

## 三　法向的一侧全单

记 $\beta=\pi_\perp\nabla J$ 为法向导数，$E_k=V\otimes L^k$。则
$$
             \beta'=O_*(\delta),\qquad
             \delta\beta'':T^{0,1}X\otimes E_k
                                  \longrightarrow (\operatorname{im}J)^\perp
                   \quad\text{有一致上下奇异值界}.                     \tag{4}
$$
第一项由 $\pi_\perp$ 消去 $R^{-1/2}$ 的导数，余项取 $D_0'' A$ 的伴随。第二项由 $J$ 与 $j_k\otimes(V\hookrightarrow\mathbf C^t)$ 只差 $O_*(\delta)$，故法向缩放导数也只差 $O_*(\delta)$。后者的主项为第一节的缩放导数张 $V$ 的等距嵌入，故在整个张量积上有统一正的最小奇异值。这一步比只要求基切向的标量下界更强，下一页用它作矩阵校正。
