# 非单项式尖点的额外项由两条相反过滤给出

仍用 [245](./245-cusp-many.zh.md) 的光滑仿射复曲线 $U=\operatorname{Spec}B$。先在一个点选局部参数 $t$ 和整数 $e\ge2$。取任意含单位的 $k$ 子代数
$$
          R\subset k[t]/(t^e),\qquad k=\overline{\mathbb Q}.
$$
令 $A\subset B$ 为截断在 $\mathbb C\otimes_k R$ 中的函数。这里只要求有限局部子代数在所选坐标下从 $k$ 来，仍不限制曲线和参数。置
$$
   L=(k[t]/t^e)/R,\qquad R_n=\{f\in k[t]/(t^{en}): f\bmod t^e\in R\},
   \qquad C=HH(X/k).
$$
$C$ 在此表示混合复形，$V=H_0(C)=HH_0(X/k)$。对 $E_n=HH(R_n/k)$ 给出
$$
 \pi_n:H_1(E_n)=\Omega^1_{R_n/k}\to L,\qquad
              f\,dg\mapsto\int_0^t f(\tau)g'(\tau)\,d\tau\bmod R     \tag{1}
$$
即先映到 $k[t]/t^e$ 的普通一形式，再逐项积分。它消去 $HN_1(E_n)$ 的边缘像。确实 $HP_1(R_n/k)=HP_1(k/k)=0$ 由幂零不变性，而 $HC_0(R_n/k)=R_n$，故这些边缘都来自恰当微分。

记 $P_s^{\infty}=\bigcap_n P_s(E_n)$，$U_s(C)$ 和 $P_s(E_n)$ 如[253](./253-mixed-match.zh.md)。每个 $s$ 只需到降链稳定为止，不在此指定有效停止阶。对 $\eta\in HN_1(XU/k)$，取 [246 式 (3)](./246-cusp-local.zh.md) 给出的正次原函数模 $R$，记为 $J_R(\eta)\in V\otimes_k L$。定义
$$
 D_R(X)=\sum_{s=1}^{\lfloor(\dim X+1)/2\rfloor}
                                    U_s(C)\otimes_k P_s^{\infty}.
$$
那么有
$$
 \begin{aligned}
 \operatorname{coker}\big(HN_1(XT/k)\to HN_1(XU/k)\big)
       &\simeq (V\otimes_k L)/D_R(X),\\
 \ker\big(K_0(XT)\to K_0(XU)\oplus HN_0(XT/k)\big)
       &\simeq (V\otimes_k L)/
           \big(D_R(X)+J_R\operatorname{ch}^{-}K_1(XU)\big).
 \end{aligned}                                                       \tag{2}
$$
这里 $T=\operatorname{Spec}A$。张量积是 $k$ 上的，因为高阶过滤未必在任意乘复数后保持。多个不同点用各自分子和 $D_R(X)$ 的直和，最后同时扣掉同一份 $K_1$ 像。单项式情形 (1) 本身为零，恢复 245。

## 1. 截断上能出现的全部读数

$A$ 与 $B$ 的共用理想仍取 $\mathfrak m_P^e$。各个 $A$ 截断为 $\mathbb C\otimes_k R_n$，故 $X$ 的相应积在 $k$ 上就是 $X\times_k\operatorname{Spec} R_n$。其 Hochschild 混合模型可取 $C\otimes_k E_n$。为看清这里的边缘，给 $R_n$ 作单纯多项式解消，$X$ 的各仿射交集环 $D$ 在 $k$ 上几何正则。将多项式模型张量 $D$ 后，逐项用归一 HKR，绝对形式沿这两个 $k$ 因子分解，正是混合复形的带符号张量。再取单纯与有限 Čech 总化，证得所需比较。也可用域上的循环 Eilenberg–Zilber。$C$ 可取下界 $-\dim X$，因为向同维射影空间作有限投影，取标准仿射开集的逆像即可。

将一个截断类拉到 $X\times_k\operatorname{Spec}(k[t]/t^{en})$。沿 (1) 的积分只读普通 $dt$，故在上述 Künneth 分解里，正是投到 $H_0(C)\otimes H_1(E_n)$ 再作 $1\otimes\pi_n$。其它次数的第二因子投到普通 $dt$ 都为零。按 253，在第 $n$ 层的全部读数为
$$
                         \sum_s U_s(C)\otimes P_s(E_n).
$$
$s$ 的范围有限，每个右侧因子又在固定有限维 $L$ 内递减。因而这些和的交精确为 $D_R(X)$。确实各条有限多份降链均会稳定。来自 $XT$ 的任意一次类在各层都有读数，故必须落在该交中。

## 2. 如何把各自选择的高层原像用于低层

由中国剩余及 $\mathcal B(fv)$，$J_R$ 是满射。若 $J_R(\eta)\in D_R(X)$，对每个 $n$ 单独选取一份 $XA_n$ 的一次负循环类，拉回至 $XB_n$ 后与 $\eta$ 作差，记为 $\theta_n$。这些选择不要求相容，而 $\theta_n$ 的截断原函数模 $R$ 为零。

固定要检测的低阶 $r$。在归一化侧取一层 $n\ge r$，使从 $n$ 到 $r$ 的普通分次形式投影之核在 $HH_0$ 上送零。由 246 第三节的 pro-HKR，此层存在，且与 $\theta_n$ 的选择无关。对 $\theta_n$ 用 246 式 (2) 的缩放公式。其常数项来自 $X$，而 $h\bar\theta_n$ 的普通形式原函数在模 $t^e$ 后落在 $V\otimes R$，因为读数为零。故这份普通原函数在真实 $HH_0(XA_n/k)$ 中有提升，即把全部保留的多项式系数与 $X$ 的 Hochschild 类相乘。
拉回后可能与 $h\bar\theta_n$ 有差，但差落在刚才的核，在低阶 $r$ 必为零。由 $\mathcal B$ 的自然性，$\theta_n$ 在低阶 $r$ 的限制来自 $HN_1(XA_r/k)$。加回先前选的类也一样。

因此 $\partial\eta$ 在每个低阶相对群中为零，按 246 式 (1) 它自身即零。这就证明 (2) 第一式，第二式仍由 245 的整比较给出。整个论证没有把 pro 零用作逐层核零，也没有将任意选择的一族截断原像当成相容族。
