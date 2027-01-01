# 曲面对应的像与半正规化上驻定弧的导数

工作手证。[142](./142-betti-first.md) 用贝蒂有理检验消去周期。这里改用**全部光滑射影曲面**，使奇性下界对一般复方向也有效，并把各条曲线的结论放到同一个点的切空间里。

令 $X$ 光滑连通复射影，$n=\dim X$，$p\ge1$。写
$$
  B^p(X)=\sum_{Y,\Gamma}
       \Gamma_*H^2(Y,\mathbb Q)\subset H^{2p}(X,\mathbb Q),
  \qquad B^{p,p}=B^p(X)_{\mathbb C}\cap H^{p,p}(X).
$$
$Y$ 遍历光滑连通复射影曲面，$\Gamma\in CH^{p+1}(Y\times X)_{\mathbb Q}$。这里
$\Gamma_*u=(\operatorname{pr}_X)_*(\operatorname{pr}_Y^*u\cdot[\Gamma])$。$B^p(X)$ 是有理霍奇子结构，理解时补上 Tate 扭转。因目标有限维，和可以取有限和。

* $A^p(X)\subset B^p(X)$，取 $Y=\mathbf P^2$ 与直线类外乘任意代数类。
* $B^p(X)$ 上的有理霍奇类恰为 $A^p(X)$。有限份 $H^2(Y)$ 经扭转后到 $B^p$ 的满射在可极化纯有理霍奇结构中分裂，故可把有理霍奇类提升到若干有理 $(1,1)$ 类，再用 Lefschetz $(1,1)$ 定理。这里没有断言分裂本身由代数对应给出。
* 特别，$B^{p,p}$ 可以远大于复代数张成，却不多收任何有理霍奇反例。其上方整个有理子结构的 Hodge 水平至多二。本文不把 $B^p$ 等同于通常的余维 $p-1$ 支撑过滤。

## 一　消去曲面就能消去任意射影参数的周期

取 $\lambda:H^{p,p}(X)\to\mathbb C$ 消去 $B^{p,p}$，在其它型上取零。给任意射影概形 $R$ 及其上的完美族 $\mathcal U\in\operatorname{Perf}(X\times R)$，有
$$
        \theta_\lambda(\mathcal U)
        =(\lambda\otimes1)
                \operatorname{ch}_{p+1}^{(p,1)}(\mathcal U)
                   \in dH^1(R,\mathcal O_R)\subset H^1(R,\Omega_R^1).
                                                                    \tag{1}
$$
先拉回到任一光滑射影曲面 $Y\to R$。按 142，周期的二次分量在 $Y$ 上是
$$
             \mu_Y=(\lambda\otimes1)
                     \operatorname{ch}_{p+1}^{2p,2}(\mathcal U_Y)
                         \in H^{1,1}(Y) .
$$
它与任意 $u\in H^{1,1}(Y)$ 的交数就是 $\lambda(\Gamma_*u)$，其中 $\Gamma$ 取 $\mathcal U_Y$ 的代数陈特征的相应分量。故 $\mu_Y=0$。对所有光滑射影参数模型，维数大于二时截至光滑完全交曲面，用弱 Lefschetz 的二次单射。维数一时乘 $\mathbf P^1$ 后再用截面，零维显然。

在 $R$ 上，周期 $\mu$ 因此落在 $W_1H^2(R)$，理由同 142 的真超解消。另一方面，取全体有理 Künneth 分量的映射
$$
 H^{2p}(X,\mathbb Q)^\vee(-p-1)\longrightarrow H^2(R,\mathbb Q),
$$
其源纯权二，像与 $W_1$ 交零。即使 $\lambda$ 是复泛函，$\mu$ 也在这份像的复化内，故仍为零。此处也可比较并行笔记 rank-slope-XXXV 的完整有理像论证。接着完全按 142 的混合复形到普通形式的连接得到 (1)。这里无需 $\lambda$ 本身为有理态射。

## 二　一点的一阶缺口可以线性计量

以下把 $R$ 先换为 $R_{\rm red}$，这不影响任何约化参数曲线。设
$$
  \nu:\widetilde R=R^{\rm sn}\to R,\qquad
  D_R=\nu_*\mathcal O_{\widetilde R}/\mathcal O_R,\qquad
  K_r=\ker\left(d\nu:T_{\tilde r}\widetilde R\to T_rR\right).
$$
$\nu$ 在复点是同胚，$\tilde r$ 唯一。给定 $r$，每个 $\lambda$ 如上，存在一个 $\sigma_\lambda\in H^0(R,D_R)$，使其在 $r$ 处的局部代表 $\tilde f$ 满足下述公式。对**每一条**尖点有理曲线 $g:C_*\to R$，把尖点送到 $r$，记复合正规化后提升至 $\widetilde R$ 的态射为 $\tilde g:C\to\widetilde R$，有
$$
 \theta_\lambda(g^*\mathcal U)\longmapsto
             \pm\partial\left(
              (d\tilde f)_{\tilde r}\big(\tilde g'(0)\big)\,ds
                         \right)
           \quad\text{于 }H^1(\mathcal R).                            \tag{2}
$$
这里沿用 [174](./174-cuspidal-bundle.md) 的 $\mathcal R$ 及单射 $\partial$。整体号取决于连接的约定。$\tilde g'(0)\in K_r$，故右边与局部代表无关。提升的存在性直接用半正规化的泛性质，或把有限同胚沿 $C\to R$ 拉回再取约化，得到到光滑曲线的有限双有理同构。

证明。取 (1) 中 $d\eta=\theta_\lambda$。由 142 用到的满射 $H^1(\widetilde R^{an},\mathbb C)\to H^1(\widetilde R,\mathcal O)$，可以减去一份来自 $H^1(R^{an},\mathbb C)$ 的类，使 $\eta$ 拉至 $\widetilde R$ 为零，且不改变 $d\eta$。于是 $\eta$ 来自
$$
           H^0(R,D_R)\xrightarrow{\delta} H^1(R,\mathcal O_R)
$$
的一份截面 $\sigma_\lambda$。所需选取都可对一组基完成后线性延拓。

拉到 $C_*$ 后，正规化的商层是支撑于尖点的一维层，局部为 $s\mathbb C[s]/s^2$。$\sigma_\lambda$ 的像就是
$\tilde f(\tilde g(s))-\tilde f(\tilde r)\bmod s^2$。可由两排正规化短正合列的态射看出，亦可取局部代表，在交叠上作差。若该像等于 $b s$，其边界在 $\mathcal O_{C_*}$ 上以尖点附近取提升 $bs$、其余取零的两片差给出。取 $d$ 后，拉到 $C$ 的一余圈即为 $b\,ds$ 与零的差。在 $C$ 上这已有所给的零次原像，它限制到 $D=(s^2=0)$ 正好为 $b\,ds$。按同伦纤维定义，其相对一阶类就是 $\pm\partial(b\,ds)$。由此得 (2)。

因此，固定 $\mathcal U$ 和 $r$，若若干尖点曲线 $g_i$ 的相对读数在 $\lambda_j$ 下给出矩阵 $(b_{ji})$，则
$$
         \operatorname{rank}(b_{ji})
         \le \dim \operatorname{span}\{\tilde g_i'(0)\}_i
         \le \dim K_r,\qquad
         \operatorname{rank}(b_{ji})\le h^0(R,D_R).                   \tag{3}
$$
此处所有曲线要用同一个 $R$ 上的同一份族。对每条曲线各自知道其提升不驻定，并不自动给出这个秩界。
