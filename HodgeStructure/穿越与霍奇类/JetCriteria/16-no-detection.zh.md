# 小余维边界的一般成员检不出本原有理霍奇类

**手证，待独立复核。** 取[第 15 份](./15-singular-forms.zh.md)的 $X,L,n=2p,d$ 和余维界。设 $T\to |L^d|$ 来自光滑不可约代数参数空间，微分余维一般地满足该界。记 $B_t$ 为相应除子。则在 $T$ 的一个稠密开部上
$$
 \boxed{\ \beta|_{B_t}=0
 \quad\text{对一切 }
 \beta\in H^{2p}(X,\mathbb Q(p))_{\rm prim}\cap H^{p,p}(X).\ }
 \tag{1}
$$
此处本原相对 $L$。允许 $B_t$ 有正维奇点。

## 1　准备解消

记 $\mathcal B\subset X\times T$ 为总关联。缩小 $T$ 后，$B_t$ 的所有奇点都在第 15 份的 $Z(\tau_t)$ 中。对相对奇点集取有限个光滑分层，舍去非支配层的像闭包并用泛光滑性，使每层到 $T$ 光滑。于是参数切向量都可提升为沿奇点集的切向量，代入 $f=0$ 的全微分，由 $d_X f=0$ 得所有参数偏导也为零。

故 $\dim\operatorname{Sing}B_t\le p-1$，由第 15 份的同一 Hilbert 函数估计。特别地 $B_t$ 约化且一般点光滑。取总关联解消 $\widetilde{\mathcal B}\to\mathcal B$，在光滑处为同构。再缩小 $T$，使解消族光滑射影，每个纤维 $\widetilde B_t$ 的各分量都在原纤维光滑部分上有稠密开集。后一点可由例外集各分量的维数和泛纤维维数公式保证。记 $q_t:\widetilde B_t\to X$ 为合成。

## 2　把一份本原类乘上全部参数微分

固定 $t$，$s=\dim T$，取 $\nu\ne0$ 于 $\det T_t^\vee T$。在第 15 份中取 $V=T_tT$，$u$ 为局部平凡化下的方程导数。于是 $b=2p+s$。写
$$
 J=\operatorname{im}\left[
  \Lambda^{p+s}E|_{B_t}\xrightarrow{\tau_t\wedge}
       \Lambda^{p+s+1}E(B_t)|_{B_t}\right].
$$
由定义有正合列
$$
 0\to\Lambda^{p+s+1}E\to M_{p-1}\to J\to0 .
 \tag{2}
$$
$H^p(X,M_{p-1})=0$，故 $H^p(J)$ 的连接为单射。

将 $\beta$ 视为 $H^p(X,\Omega_X^p)$ 中的类。由 $\beta\wedge\nu$ 在 $B_t$ 的限制得 $\eta\in H^p(J)$。其连接正是
$$
 \pm c_1(L^d)\wedge\beta\wedge\nu=0 .
$$
确实用 Čech 代表，局部提升取 $(d_{\rm total} f_i/f_i)\wedge\beta\wedge\nu$，其中总微分在参数点 $t$ 的值保留全部参数方向。交叠的差给转移函数的对数微分，所有额外的参数微分都由 $\nu$ 消掉。于是 $\eta=0$。

原簇和参数的形式拉回到总解消，在纤维上给出
$$
 J\longrightarrow (q_t)_*
   \bigl(\Omega^{p+s}_{\widetilde{\mathcal B}}|_{\widetilde B_t}\bigr).
 \tag{3}
$$
理由是，若环境形式和 $\tau_t$ 楔乘为零，在 $B_t$ 光滑处它就是含法向微分的形式，在总关联上拉回为零。限制到解消纤维的丛为局部自由，由稠密性处处为零。因此拉回通过 (2) 中实际使用的像层。将 $\eta$ 沿 (3) 再到解消的上同调，得到
$$
 q_t^*\beta\wedge\nu=0
 \quad\text{于 }H^p(\widetilde B_t,
                  \Omega_{\widetilde{\mathcal B}}^{p+s}|_{\widetilde B_t}).
 \tag{4}
$$
不能直接约去 $\nu$。虽然乘 $\nu$ 在相对形式层上是单射，对上同调未必单射。

## 3　用整体延伸的配对消去这个风险

取总解消的光滑射影紧化 $M$。任意 $w\in H^{p-1}(M,\Omega_M^{p-1})$ 先限制到 $\Omega^{p-1}_{\widetilde{\mathcal B}}|_{\widetilde B_t}$，再与 (4) 相乘。利用
$$
 K_{\widetilde{\mathcal B}}|_{\widetilde B_t}
       = K_{\widetilde B_t}\otimes\det T_t^\vee T
$$
及迹，可得
$$
 \int_{\widetilde B_t}q_t^*\beta\, w|_{\widetilde B_t}=0.
 \tag{5}
$$
此处 $w$ 含参数微分的部分不作贡献。

若 $q_t^*\beta\ne0$，这是一份单值不变的 $(p,p)$ 类。取解消族上的相对丰沛类 $h$。硬 Lefschetz 给出 $\widetilde B_t$ 上唯一的 $\xi\in H^{2p-2}$ 使 $h\xi=q_t^*\beta$。它单值不变，且为 $(p-1,p-1)$ 型。在 $\xi$ 的 Lefschetz 分解上逐个本原分量调整正负号以给出极化，得到同样不变的 $(p-1,p-1)$ 类 $\xi'$，满足
$\int_{\widetilde B_t} q_t^*\beta\,\xi'\ne0$。这是 Hodge–Riemann 双线性关系，不能不加说明地直接使用未调号的交型。由 Deligne 整体不变循环定理，$\xi'$ 来自 $M$，其中只需取 $(p-1,p-1)$ 分量。与 (5) 矛盾。

于是 $q_t^*\beta=0$。由约化射影簇的解消正合列，
$H^{2p}(B_t)\to H^{2p}(\widetilde B_t)\oplus H^{2p}(\operatorname{Sing}B_t)$
的核来自例外集上一次数的上同调，权至多 $2p-1$。奇点集的 $H^{2p}$ 由维数为零。原簇上的类纯权 $2p$，严格性推出 (1)。

## 4　它消掉的误差

由 (1)，任意支撑在这样一个 $B_t$ 上的中间有理霍奇类 $\zeta$ 都在
$$
 c_1(L)\cdot\operatorname{Hdg}^{p-1}(X).
 \tag{6}
$$
因它与所有本原有理霍奇类配对为零，而本原 $(p,p)$ 实部分的交型定号。这里只有**本原投影**的消失。一般情形不能把 (6) 直接写成代数类，也不能假设某个代数循环的本原投影仍代数。
