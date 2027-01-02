# 弱读数与可分裂的纯 Tate 读数

沿 [664](./664-regulator-lattice.zh.md)、[665](./665-regulator-node.zh.md)，不改 $Y,P,\Sigma,E$。在有理混合霍奇结构中有
$$
 \begin{aligned}
       K_Y &\simeq\operatorname{Gr}^W_{-2p+2}H_{2p-1}(Y),\\
       K_Y^{\rm lin}
       &\simeq
       \operatorname{im}\!\left(
          \operatorname{Hom}_{\rm MHS}
             (\mathbf Q(p-1),H_{2p-1}(Y))
                    \longrightarrow K_Y
                            \right).
 \end{aligned}
$$
为避免第二行记号混淆，末端仅指把态射对 $\mathbf Q(p-1)$ 的标准有理生成元求值，再投到第一行的有理向量空间。这里没有取数值等价。

## 一　完整权商

在解消方块中取正合列
$$
   H_{2p-1}(P)\oplus H_{2p-1}(\Sigma)
      \to H_{2p-1}(Y)\to H_{2p-2}(E)
      \to H_{2p-2}(P)\oplus H_{2p-2}(\Sigma).
$$
首项纯重 $-2p+1$，其中 $\Sigma$ 项为零。$E,\Sigma$ 的 $2p-2$ 次恰是各自的顶维分量基本类，自由且纯 Tate。于是中间箭头的像正是 (664.1) 中的 $K_Y$，得到第一行。特别该处没有更高权。

## 二　哪些向量真从一根 Tate 子结构取到

令 $U=P-E=Y-\Sigma$，用开限制
$$
          H_{2p-1}(Y)\hookrightarrow
          H_{2p-1}^{\rm BM}(U)
                      =H^1(U)(p).
$$
这是单射因 $H_{2p-1}(\Sigma)=0$，像是向 $H_{2p-2}(\Sigma)$ 的边界核。$P,E$ 版本的边界就是沿各除子的留数，按同一统一取向再推至 $\Sigma$。

$H^1(U)$ 中从 $\mathbf Q(-1)$ 给出的每一份有理向量，乘一个整数后都是可逆函数的 $d\log/(2\pi\mathrm i)$。确实由 [Deligne，Théorie de Hodge II，定理 3.2.5](https://www.numdam.org/item/PMIHES_1971__40__5_0.pdf#page=32) 的对数过滤，$F^1$ 中的类有闭全纯对数一形式代表。清分母后令周期落在 $2\pi\mathrm i\mathbf Z$，取积分再指数，得单值可逆函数。各条分支的小圈给出整数留数，去掉相应局部单项式后为无零全纯单位，故延为亚纯函数，在射影 $P$ 上即有理函数。反向从 $\mathbf G_m$ 拉回即可。

因此上述 Tate 向量恰给除子支撑在 $E$ 的函数组合。落在 $H_{2p-1}(Y)$ 的像中恰要求留数除子在 $\Sigma$ 上推为零，因顶同调中可按不可约分量逐枚验证。用混合霍奇结构态射的严格性取回，得第二条等式。
