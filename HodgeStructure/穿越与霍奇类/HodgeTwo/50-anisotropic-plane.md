# 50　模二最后一张各向异性二面，任意高周期的整实现

设 X 为复射影 $K3^{[2]}$ 型四维簇，超越格上的自伴有理霍奇自同态全为标量，$\rho=\operatorname{rk}N\ge5$。令 $\alpha$ 是二幂扭曲，
$$
   \alpha+\Delta_X=[b/m],\quad m=2^a>1\text{ 为精确周期},\qquad
   W=\bar N+\langle\bar b\rangle\subset L/2L .
$$
记 $M=M(X,\alpha)$，采用 [49](./49-square-action.md) 的坐标。

**定理。** 假设 W 的交型模二不恒为零。则
$$
        K_0(X,\alpha)\longrightarrow
                  \operatorname{Hdg} K^0_{\rm top}(X,\alpha)
                       \quad\text{整满射}.
\tag{1}
$$
尤其**不要求** W 含光滑迷向点，也不要求二阶或任何第二层条件。当 $\rho=11$ 且 $\bar\delta\notin W$ 时自动成立，因而包括 $\Delta_X\notin\langle\alpha+\Delta_X\rangle$ 的全部二幂输入。

若 W 含光滑迷向点，由 [30](./30-reachable.md) 与[第 886 份](../886-半例外扭曲的一个整生成元来自二次幂.md) 已得。其余情形，非退化交替部分只能是二面，因为四维非退化二次空间在二元域上已有非零迷向点。这二面必各向异性，且 Q 在交型根基上恒零，否则向非根基向量加一枚根基向量可得到光滑零点。于是 $\bar\delta\notin W$，因为 $\bar\delta$ 在环境根基上且半平方为一。

秩十一时，若 $\bar\delta\notin W$，则 W 在二十二维非退化交替商中的像为十二维，超过全迷向维数十一，故交型不可能恒零。这也证明上述自动性。

## 1　每个非根基向量都可以选正根或负根

令 $u=(m,b,0)$，$f=(0,0,1)$，则
$$
     M=\mathbb Zu\oplus N\oplus\mathbb Z f,\qquad
             Q_M(Zu+n+kf)=Q(Zb+n)-mZ k .
$$
其模二商除去根基后仍是上述各向异性二面，环境模二像不含 $(0,\bar\delta,0)$。

取任一 $\bar D=(\bar Z,\bar n,\bar k)$ 不在 $M/2M$ 的根基，任取 $\epsilon=\pm1$。我们要得到
$$
                    D\bmod2=\bar D,\qquad Q_M(D)=\epsilon .
\tag{2}
$$
先固定 $k_0=0$ 或一代表 $\bar k$。方程 $Q(Zb+n)-mZ k_0=\epsilon$ 在模二已成立，且在 Z 或某个 n 坐标导数为奇数。若导数可取在 n 上，先取 Z 为非零整代表再提升该坐标。若只能取在 Z 上，先取整提升 n 使 $Q(n)\ne\epsilon$，再逐位提升 Z，所得二进解的 Z 必非零。

设二进解为 $(Z_*,n_*)$，$j=\nu_2(Z_*)$。取正整数 Z 同余于 $Z_*$ 模 $2^{a+j+1}$，且与 $\det N$ 的奇部互素。在 Z 的每个奇素因子 l 处，N 的非退化二面可表示 $\epsilon$ 模 l，沿导数单位提升至所需精度。合用中国剩余定理选整 n，在二处保留 $n_*$ 模 $2^{a+j+1}$，在 Z 的奇部满足半平方条件。

于是 $k=(Q(Zb+n)-\epsilon)/(mZ)$ 是整数，且 $k\equiv k_0\bmod2$。故 (2) 成立。这里既固定了首坐标的剩余类，也固定了末坐标的剩余类。

## 2　负根给无迹部分，正根给一枚偶迹

在 $\mathbb Z_{(2)}$ 中记
$$
    I=\operatorname{Sym}^2 M_{(2)},\quad I_0=\ker(\operatorname{tr}:I\to\mathbb Z_{(2)}),
         \qquad I_{\rm ev}=\{A\in I:\operatorname{tr}(A)\in2\mathbb Z_{(2)}\}.
$$
则
$$
                     \pi(I_{\rm ev})\subseteq
                             \mathcal V_X(A_{\alpha,(2)}).
\tag{3}
$$

证明。对每个非根基 $\bar D$ 用 (2) 取**负**根 D。每个 $\bar V\perp\bar D$ 都可提为 $V\in M$，满足 $(D,V)=0,\ Q_M(V)>0$。事实上先取任意整提升 $V_0$，再取 $(D,T)$ 奇的 $T\in M$。则
$$
                            (D,T)V_0-(D,V_0)T
$$
已给正确的模二位置及整正交。加 $D^\perp\cap M$ 中一枚正平方整向量的充分大偶数倍即可。按 [49 式 (7)](./49-square-action.md)，$3DV$ 来自实际代数类，且三在二处可逆。

把 $M/2M$ 写作各向异性二面 $\langle a_1,a_2\rangle$ 与根基 R 的直和。二面可取 $(a_1,a_2)=1$。迹映射因此在二处有截面，$I_0$ 的模二约化正是模二迹核。此核除 $a_1a_2$ 外含全部标准二次单项式。$a_i^2$ 与 $a_iR$ 已经是所构造的乘积，因为模二每个自配对均为零。对 $w,w'\in R$，再用
$$
                       ww'=(a_1+w)w'-a_1w'
$$
即得剩余乘积。故这些**整正交**乘积在 $I_0$ 内张满，因可从中取行列式为二进单位的一组。对它们 $\pi$ 为恒等。

再由 (2) 取一枚**正**根，按 [49 式 (6)](./49-square-action.md)，$5\pi(D^2)$ 来自实际代数类。$5D^2$ 的迹为十，恰生成偶迹理想。于是得到 (3)。负根部分用到了代数循环上真正存在的正交乘积，不能只用两个正根的平方作差并除二。

## 3　每份目标都能读回这个偶迹格

令
$$
        x=b-(m/2)\delta,\qquad B=x/m,\qquad B_*=b/m .
$$
有 $\bar x\notin\bar N+\langle\bar\delta\rangle$，所以 $\alpha$ 的精确周期仍为 m，且 $(x,T_X)$ 有奇数读数。后者同 [46](./46-two-visible.md)，因为模二时 $T_X$ 是 $\bar N$ 的正交补。

依 [第 854](../854-除子格不含模二根基时的四次类与两份整性检验.md)、[855](../855-周期在超越格上完整可见时的精确指数.md) 份，目标在二处的前三项可写成
$$
             (2m^2 z,\ mH,\ S+cC),\qquad
       z,c\in\mathbb Z_{(2)},\quad H\in N_{(2)},\quad
                 S\in\operatorname{Sym}^2N_{(2)},
$$
且
$$
                   2z Q(x)+(x,H)+\ell(S)+10c\equiv0\bmod m ,
                      \qquad \ell(vw)=(v,w).
\tag{4}
$$
此处 $m^2H^2/2$ 本身是整除子乘积。四次上的标量性只用[自伴部分](./22-integrality.md)。适用第 855 份时也有足够的超越维数，因为 W 模二的根基外仅有二面，且它不含全格根基方向。其在二十二维交替商内至多十二维，所以 $\rho\le11$。

置
$$
          t=\frac{2z Q(b)+(b,H)+\ell(S)+10(c+m^2z/4)}{m},
         \qquad A=z u^2+uH+S+tuf .
$$
由 (4) 得 $t\in\mathbb Z_{(2)}$。确实，$2Q(x)-2Q(b)$ 和 $(x-b,H)$ 被 m 整除，$10m^2/4$ 也被 m 整除。于是
$$
             \operatorname{tr}(A)=-10(c+m^2 z/4)
                                   \in2\mathbb Z_{(2)} .
$$

由 (3)，$\pi(A)$ 是一枚局部代数虚类的完整张量，即 [49 式 (1)](./49-square-action.md) 所定义的 $\mathcal V$ 值。核对其低次。用 $e^{-B_*}$ 作用后，u 变成 $m e-Q(b)f/m$，H 的中间项不变。按 49 式 (2)，$e^2,eL,\operatorname{Sym}^2 L$ 分别给秩 $2m^2z$、一陈 $mH$ 以及
$$
       S-\frac{\operatorname{tr}(A)}{25}\Theta
                  = S-\frac{\operatorname{tr}(A)}{10} C
$$
这份四次 Mukai 项。再扣除 Todd 平方根的贡献 $(2m^2z)C/8$，正好得到 $S+cC$。由[第 867 份](../867-用同扭系数逐层补齐六次与八次.md) 的曲线及点输出，可将剩余项逐一补齐。其它素数处直接去掉扭曲。证得 (1)。

这条构造处理的是给定扭曲下每一份整拓扑霍奇 K 类，并未把所有这些类各自表示成单一向量丛。两条正面几何输入在 [47](./47-positive-root.md) 与 [48](./48-negative-root.md)，它们和本篇的组合仍是手证。
