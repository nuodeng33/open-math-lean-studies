# 同一份连续阶数引理检测真实多项式幂的支撑

[第 57 份](./57-correlated.zh.md)的关键一步是任意非零复系数的多项式 $P$，即使支撑中多种乘积产生相同指数后相消，仍能在某一阶检测到指定的剩余角色。这里重新使用仓库的 OrderWindow.visible，加强成任意起始阶数，并在 Lean 中直接导入同一个 WindowCore 文件。

## 1　不要求权为素数，不要求群作用自由

设 $G$ 为有限群，$K$ 为域，$P\in K[x_i:i\in I]$ 非零。对每个坐标给一乘法角色 $\theta_i:G\to K^\times$，令 $gP=P(\theta_i(g)x_i)$。对指数 $m$ 记
$$
              \theta^m(g)=\prod_i\theta_i(g)^{m_i}.
$$
令 $S=\{gP:g\in G\}$ 只取不同的多项式，$r=|S|$。若乘法角色 $\chi$ 满足
$$
                 gP=hP\quad\Longrightarrow\quad\chi(g)=\chi(h),   \tag{1}
$$
则对**任意**给定 $b\ge0$，必有
$$
          b\le q<b+r,\qquad m\in\operatorname{supp}P^q,
                              \qquad \theta^m=\chi .               \tag{2}
$$
尤其所有实际支撑指数的角色所生成的乘法幺半群都满足 (1)。因为 $G$ 有限，这已经包含它们的逆。这个结论在系数域特征除群阶时也成立。证明中没有除以群阶。

对轨道中的每个不同多项式 $Q=gP$，赋予非零系数 $w_Q=\chi(g)^{-1}$。按 (1) 它良定义。在整环 $K[x_i]$ 上应用同一份连续阶数引理，得到所需区间中的 $q$ 使
$$
                         R=\sum_{Q\in S}w_Q Q^q\ne0 .
$$
$G$ 置换这些不同的轨道点，故 $gR=\chi(g)R$。于是 $R$ 的每个非零系数都在指定角色上。各个 $Q^q$ 都从 $P^q$ 作对角缩放得到，没有新增指数。取 $R$ 的任意非零项即证 (2)。

## 2　这个幅度不能一概缩短

在复数域令 $G=\mu_r$ 只缩放 $x$，取 $P=x$，其轨道有 $r$ 项。若目标角色为 $\zeta\mapsto\zeta^{b-1}$，则 $P^q$ 在 $q=b,b+1,\ldots,b+r-2$ 全部没有该角色，恰到 $q=b+r-1$ 才有。这个例子说明任意起始阶数的**支撑检验**本身有锋利界。它没有证明每一个具体几何问题都要用同样多的微分。

在第 57 份的应用，取 $G=(\mu_d)^N$，则 $r=|L|$。于是即使故意漏去最早的一整段导数，仍然可以在后面任意连续 $|L|$ 个微分阶数中找回所需的全部角色。最终读出仍要用独立对角参数区分具体指数及费马留数降阶。这里没把一枚纯角色投影和真实出现的单项式混为一谈。

## 3　Lean 接口与实际边界

[PhaseAction](./PhaseProof/PhaseAction.lean) 在 MvPolynomial 上定义并验证真实对角变换及其指数读数。[PhaseClass](./PhaseProof/PhaseClass.lean) 从原多项式支撑导出 (1)，对轨道去重，验证权重在变换下的关系。[PhaseWindow](./PhaseProof/PhaseWindow.lean) 的 hitCharacter 证明 (1) 到 (2)，fromSupport 仅需 $\chi$ 属于原支撑所生成的幺半群。源文件直接导入 WindowCore，调用 OrderWindow.visible 而非把其结论重新作为假设。

这个 Lean 包覆盖一般有限群和域上的多项式支撑定理。应用于霍奇类时要将剩余指数转为角色、用费马周期降阶及几何来源，这些工作尚未加入该包。上面第 2 节的锋利例子也是手证。
