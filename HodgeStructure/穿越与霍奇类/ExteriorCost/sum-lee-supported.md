# 孤立奇点的充分必要条件。只在总空间上找两端均有支撑的一枚对应

沿 [317](./sum-lee-isolated.md) 的记号与前提。再假设每个 $E_k$ 由若干满足 $B$ 的光滑射影簇的指定次数，经实际代数对应并允许 Tate 位移张成。例如 $Q$ 有 [197](./sum-boundary-weights.md) 的有限分层来源即可。令
$$
                    \bar A_o=A_o/(A_o\cap A_o^\perp)
                            \simeq C_{d-1}\subset H^{d+1}(D).
$$

**工作定理。** $k<d-1$ 时全部有 $B_k(D)$。余下的 $B_{d-1}(D)$ 等价于
$$
 \boxed{\quad
  \exists Z\in\mathrm{CH}_m(Y\times Y)_{\mathbf Q},\qquad
    (w,v)\longmapsto \int_{X^2}(p_Y\times p_Y)_*Z\,
                                   \operatorname{pr}_1^* w
                                   \operatorname{pr}_2^* v
     \text{ 在 }\bar A_o\text{ 上非退化}.
          \quad}
\tag{1}
$$
这里 $p_Y:Y\to X$ 为包含，$m=d+1$。以 $(w,v)\in A_o^2$ 计算，任意这样的 $Z$ 都不读根基，因可提升到 $D^2$ 后只读 $p^*w,p^*v$。允许 $\bar A_o=0$，这时取 $Z=0$。此式不要求在 $A_o$ 上选取一组霍奇类，更不要求它只含 $(p,p)$ 的类。

## 一　低次及充分性

写 $V,V',E_k,U,M$ 如 317。使用该页构造的 $\Gamma_k$。若 $k=d-1$，取 (1) 的 $Z$ 提升至 $D^2$ 上的 $\Theta$，余维恰为 $d-1$，因为两端维数和为 $2d$。其在 $C_k$ 上诱导的型非退化。

因此在 $E_k^\perp=MU\oplus C_k$ 上，$\Gamma_k+\epsilon\Theta$ 给出非退化型，其中 $\epsilon$ 取一般有理数。确实行列式里 $\epsilon^{\dim C_k}$ 的系数恰为 $\Gamma_k$ 在 $MU$ 上与 $\Theta$ 在 $C_k$ 上的两个行列式之积，因 $\Gamma_k$ 在 $C_k$ 的左右各行列均为零。若 $k<d-1$，直接取 $\Gamma_k$ 即可。

再按第二个假设取同权的实际对应 $a:T\to V$，$T$ 为一批具有 $B$ 的簇的某些次数之和，$\operatorname{im}a=E_k$。以相应次数投影和代数极化逆 $\Phi$ 得到
$$
                             S=a\Phi a^{\mathrm t}:V'\to V.
$$
此型的左右根基均恰为 $E_k^\perp$，因 $\ker a$ 为子霍奇结构，在源极化下非退化。由此在已有对应上再加 $\lambda S$ 即可在整个 $V'$ 上得到非退化型。只须在 $E_k^\perp$ 及其任一直和补内看行列式最高项，如 309。两次改动都是实际代数对应。再在 $D$ 上任取丰沛类，按 Cayley–Hamilton 取得所需逆。

## 二　必要性

若 $B_{d-1}(D)$ 也成立，则整个 $D$ 有 $B$。取 $H^{d+1}(D)$ 上的代数极化，由其本原分解、带号的 Lefschetz 逆和 Poincaré 对偶给出。具体先用一份丰沛类的逆将 $H^{d+1}$ 送到 $H^{d-1}$，再逐本原串乘极化所需符号，所得
$$
                       \Theta:H^{d+1}(D)\longrightarrow H^{d-1}(D)
$$
与交型配合即为一份极化。

$C_{d-1}$ 为纯子霍奇结构，故上述极化在其上非退化。把余维 $d-1$ 的实际 $\Theta$ 经 $p_0\times p_0$ 推到 $Y^2$ 即得 (1)。整个证明没有在 $X$ 上预设 $B$。

## 三　可直接验收的情形

若在 $X\times_BX$ 中已有一枚 $m$ 维实际相对对应，作用于 $A_o$ 后在 $\bar A_o$ 上可逆，且该对应删去 $o$ 后在相对 Chow 中为零，则 (1) 自动成立。由局部化可改写成两端均在 $Y$ 的循环，按原总空间交型配对即可。因为 $\bar A_o$ 按定义带非退化型，该作用可逆使 (1) 的双线性型非退化。这里不要求 $m$ 为偶，不要求该相对对应为幂等，也不要求 $\bar A_o$ 是一批 Tate 项。

更一般地，只须其**绝对上同调类**有这样的双端支撑代数代表。只给 Betti 上同调支撑而没有相应的实际循环还不足够。
