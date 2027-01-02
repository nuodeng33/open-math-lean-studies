# 604　即使允许分歧，解析对应压缩两个半径也要付出次数

设 $X,Z$ 为光滑连通射影簇。$U,V$ 为两份迹一仿射丛，按 [第 588 页](./588-pole-affine.zh.md) 取欧氏半径 $\rho_U,\rho_V$，$V$ 用固定充分高嵌入。记 $N=\dim_\mathbf C U$。给大半径 $R,S$，一份有效整解析循环
$$
       \Gamma\subset U_R\times V_S,\qquad
                  g:\Gamma\to U_R,\quad f:\Gamma\to V_S .
$$
要求 $g$ 有限且每个分量支配 $U_R$，按重数计总次数为 $e$。不要求 $f$ 适当或有限。定义
$$
   A:H^t(Z,\mathbf C)\longrightarrow H^t(X,\mathbf C)
$$
为 $f^*$ 后沿 $g$ 取迹的作用，已按仿射丛识别。即把输入拉到 $\Gamma$，帽积基本类后沿 $g$ 适当推前取对偶，可在解消上同样计算。记 $A_{cd,ab}$ 为从 $(a,b)$ 档至 $(c,d)$ 档的块，$a+b=c+d=t>0$。

**定理。** 当 $b>0$ 时，
$$
                    \|A_{cd,ab}\|\le C e\, S^b R^{-d} .                       \tag{1}
$$
当 $b=0$ 时有 $C e(1+\log S)^{t/2}R^{-d}$ 的界。相应地，实性还给出交换 $a,b$ 同时交换 $c,d$ 后的各个界。常数与半径及关系本身无关。尤其对每个 $p\ge1$，
$$
                   \|A_{pp,pp}\|\le C e(S/R)^p .                              \tag{2}
$$
允许解析循环及 $e$ 随两个半径一起改变。

## 一　为全纯输入找有界势

令 $\alpha$ 为 $(a,b)$ 输入，范数一。取 [第 602 页](./602-pole-form.zh.md) 的 $\beta$。若 $b>0$，取
$$
            \psi=(\rho_V/S)^{2b/t},\qquad \Psi=\mathrm i\partial\bar\partial\psi .
$$
$0\le\psi\le1$，并且 $\Psi\ge c(\rho_V/S)^{2b/t}\Omega_V$，由幂函数求导即见。因此 $|\beta|_\Psi\le C S^b$，因 $t$ 形式有 $t$ 个位置，每份余向量支付缩放因子平方根的倒数。若 $b=0$，则 $\beta$ 可直接取为来自 $Z$ 的全纯形式，取 $\psi=(\log\rho_V)/\log S$。它有界且 $\Psi$ 是紧化 Kähler 形式除以 $\log S$，得 $|\beta|_\Psi\le C(\log S)^{t/2}$。

两处 $\Omega_V$ 均可用标准迹截面度量取 $\omega_V=\mathrm i\partial\bar\partial\log\rho_V$，因为这是标准 Segre 的形式。换成以迹为首坐标的度量也一致可比。

## 二　图上积分仍只有 $e$ 倍

在 $U$ 上取 [第 603 页](./603-pole-norm.zh.md) 的紧支对偶 $\theta_R$，用于读 $(c,d)$ 档。按基本类的定义，所测配对恰为
$$
              \int_\Gamma f^\ast\beta\wedge g^\ast\theta_R^{N-t,N}.
$$
第二项关于 $\Omega_U$ 范数至多 $CR^{-d}$，支撑在统一有限个法向缩放盒里，$d=0$ 时用固定紧部。各盒可保持稍大邻盒仍在 $U_R$ 内。以 $\omega_0$ 记各自缩放坐标单位度量。

在任一这样的盒 $Q$ 上，
$$
       \int_{g^{-1}(Q)}(g^\ast\omega_0+f^\ast\Psi)^N\le C e .
$$
具体将正项展开。每个 $f^\ast\Psi$ 都有同一有界势 $f^\ast\psi$，逐次把 $\mathrm i\partial\bar\partial$ 分部转到从稍大盒拉来的截断函数，Hessian 至多由 $C g^\ast\omega_0$ 控制。所用截断沿 $g$ 拉回后具有紧支撑。可在循环的解消上做全部计算，末项只剩 $\int g^\ast\omega_0^N$，等于 $e$ 倍底积分。正则部分使用 $g^\ast\omega_0+f^\ast\Psi$ 作度量时，两份形式的拉回范数均不超过原范数的常数倍。这就得到 (1) 和 $b=0$ 时的估计。无需在临界值附近先把图写成具有统一导数界的单值分支。

## 三　整数读数

若 $X=Z,\ S\le R$，且某批对应要在同一条给定的有理霍奇线上保持非零的同线作用，则必有
$$
                                e\ge c(R/S)^p .
$$
因为整循环按基本类给整作用，可取该有理线的本原整生成元，非零作用的绝对值至少一。更一般地只要求对某一固定有理互补霍奇类的配对非零，仍有此界，清两侧固定分母即可。

因此，若想从一个小球上的解析代表取得一个大球上的低价代表，不能只靠次数有界的有限多值关系把全部半径压小。这里排除的是这一种转移机制，没有对直接从头作出的有效解析循环给普遍次数下界。
