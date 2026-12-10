# MAIS O5 核心证明导读

设 $G$ 是有限群，$g=|G|$，网络宽度 $m\ge1$，权重衰减 $\lambda>0$，独立高斯初始化的标准差 $\tau>0$。网络在完整乘法表上最小化平均交叉熵加 $\lambda\|\theta\|^2$。记 $V(\theta)(a,b,c)$ 为对答案坐标 $c$ 逐行中心化的 logits，$C(\theta)=\mathbb E_{a,b}V(\theta)(a,b,ab)$ 为中心化的正确项平均值。

对非平凡不可约表示 $\rho$，目标张量是 $\psi_\rho(a,b,c)=\chi_\rho(abc^{-1})$。在均匀概率内积下，$\|\psi_\rho\|_2=1$。对共轭类 $[\rho]=\{\rho,\bar\rho\}$，谱权重 $b_{[\rho]}$ 是单位中心化张量与类内各目标张量配对的模长平方和再开方。若 $V=0$，所有权重按约定为零。关键集 $K_\varepsilon=\{[\rho]:b_{[\rho]}\ge\varepsilon\}$，其随机初始化分布记作 $\mu_t$。平凡群的关键集始终为空。

## (a) 极限分布的存在

参数收敛后，若极限参数非零，其中心化 logits 必非零。若该点的 $V=0$，沿正径向缩放仍有 $V=0$，交叉熵恒为 $\log g$，而罚项的径向导数严格为正，与临界性矛盾。因此非零极限可直接用连续性。原点极限需要控制 $V/\|V\|$，因为分子与分母同时趋零。

**平方激活。** Logits 是三次齐次多项式，目标函数解析且强制有界子水平集。Łojasiewicz 梯度不等式给出梯度流的有限长度与收敛。原点附近写 $\dot\theta=-2\lambda\theta-R(\theta)$，其中 $R$ 解析且从二阶开始。取 $s=e^{-2\lambda t}$、$z=\theta/s$。先由径向估计得到 $z$ 的有限极限，再把 $dz/ds=R(sz)/(2\lambda s^2)$ 的右边解析延拓到 $s=0$，得到 $z(s)$ 的解析延拓。由于 $V(\theta)=s^3V(z(s))$，若尾部张量恒为零则权重全为零，否则第一个非零 Taylor 系数给出归一化极限。[平方激活证明](https://github.com/nuodeng33/open-math-lean-studies/blob/e60203377f9fb84a30773043da66560a39fc0e89/NeuralNetworkResearch/MAIS-O5/PROOF.md)

**ReLU 的公共约化。** 门控超平面把参数空间划成有限个多面锥面。一个门值在其零水平集上几乎处处导数为零，故 Clarke 轨迹即使沿门控边界滑动，速度也几乎处处切于当前面。相邻公式的切向梯度一致，给出能量耗散与面上的方程 $\dot\theta=M_L\theta+e$，其中 $M_L=2(A_L-\lambda I)$ 对称，$\|e\|\le K\|\theta\|\|V(\theta)\|$。可定义函数的梯度不等式与有限长度论证给出参数收敛。令 $x=\theta/\|\theta\|$、$s=\|\theta\|^2$、$J=(\ell(sV(x))-\log g)/s$、$\delta=\lambda+J$。趋零轨迹有 $\delta\ge0$，凸性给出 $J_s\ge0$，并且

$$
s'=-4s(\delta+sJ_s),\qquad \delta'=-\|x'\|^2+J_s s'.
$$

由 $J=-C(x)+O(s)$ 得到 $C(x(t))\to c\le\lambda$，分成以下两种端点。[面方程与径向商](https://github.com/nuodeng33/open-math-lean-studies/blob/e60203377f9fb84a30773043da66560a39fc0e89/NeuralNetworkResearch/MAIS-O5/RELU-ZERO-ENDPOINTS.md)

- **指数端点 $c<\lambda$。** 此时 $\|\theta\|$ 指数衰减。有限面谱隙估计使带相对指数小误差的线性面方程具有完整首项 $e^{\nu t}(W+o(1))$，包括非零振幅。分片线性方向导数的单调性保证 $W$ 在所有尾部实际占用的面上都是同一速率的特征向量，因而可以扣除该首项，再对残差使用面方程。已由首个非零系数决定的门号固定，剩余门只看残差。若当前参数近似的 logits 已有首项 $e^{\mu t}V_0$，把 $e^{\mu t}$ 作为额外标量坐标纳入残差方程，保证误差仍是相对指数小。如果首项仅来自标量坐标，$V_0$ 就控制真实 logits。否则扣除一个新的参数首项。加入的参数指数严格递减且都来自原始有限面谱，故精确抵消也只能导致有限次扣除。终局给出非零的 logit 首项或最终恒零。[指数端点证明](https://github.com/nuodeng33/open-math-lean-studies/blob/e60203377f9fb84a30773043da66560a39fc0e89/NeuralNetworkResearch/MAIS-O5/RELU-ZERO-ENDPOINTS.md#3-exponential-collapse-and-cancellation-to-higher-order)
- **共振端点 $c=\lambda$。** 写 $J=-C(x)+sB(x)+O(s^2)$，其中 $B$ 是逐行 logit 方差的一半取平均，在每个面上为四次多项式。$c=\lambda>0$ 保证尾部方差有正下界。谱隙界与径向方程先给出 $Q=\delta/s$ 有界，再推出 $s\asymp1/t$。在无界慢时间 $d\sigma=s\,dt$ 下，$H=Q+As$ 耗散控制 $\|x_\sigma\|^2+s$。把 $x$ 投影到当前面中 $A_L$ 的 $\lambda$-特征球面，在该球面上对 $B$ 应用解析梯度不等式，得到慢时间的有限角长度。于是 $x\to x_*$，而 $C(x_*)=\lambda>0$ 保证 $V(x_*)\ne0$，给出归一化极限。[共振端点证明](https://github.com/nuodeng33/open-math-lean-studies/blob/e60203377f9fb84a30773043da66560a39fc0e89/NeuralNetworkResearch/MAIS-O5/RELU-ZERO-ENDPOINTS.md#4-the-borderline-angular-level-clambda)

**从轨迹到分布。** 每个权重都有轨迹极限。对任意固定的可测 Clarke 轨迹选取，极限权重可由整数时刻取极限得出，因而可测。有限个极限权重的分布合起来至多有可数个原子。阈值避开这些原子时，各不等式 $b_{[\rho]}\ge\varepsilon$ 几乎处处最终稳定。对有限个关键集的指标函数用有界收敛即得 $\mu_t\to\mu_\infty$。ReLU 的例外阈值集允许依赖所固定的选取。[证明与独立 AI 审计](https://github.com/nuodeng33/open-math-lean-studies/blob/e60203377f9fb84a30773043da66560a39fc0e89/NeuralNetworkResearch/MAIS-O5/RELU-ENDPOINT-REVIEW.md)

## (b) 非平凡群上的小阈值支持

**ReLU 的两个事件。** 所有输入权重严格为负的开正交域一直不开门，参数仅按衰减规律缩小。该域高斯质量是 $p_0=2^{-2gm}$，始终产生空集。另一方面，令一个神经元的 $u=v=2\mathbf 1_{\{e\}}-1$、$w=\mathbf 1_{\{e\}}$，其余参考参数为零。只有 $(e,e)$ 开门，正确项平均值为 $2(g-1)/g^3$，参数平方范数为 $2g+1$，所以单位方向的相关性为 $\kappa=2(g-1)/(g^3(2g+1))>0$。令 $a=\min\{\lambda,\kappa/2\}$。在 $J\ge-a$ 时径向因子非负，故 $s'\le0$、$J'\le0$。正部链式法则使初始条件 $J<-a$ 推出全过程 $J\le-a$。小尺度的单位峰值方向附近有一个正高斯质量的开球满足初始条件。在这个球上 $C(x)\ge a$。若 $D=\sum_{\rho\ne\mathbf1}\dim\rho$，正则特征标展开与 $\|V(x)\|_2\le1$ 给出 $\max b_{[\rho]}\ge a/D$。所以 $0<\varepsilon<a/D$ 时，空集及其补事件在整个时间轴上都有统一正概率下界，极限分布在其存在的阈值上延续这一下界。[屏障与显式高斯球下界](https://github.com/nuodeng33/open-math-lean-studies/blob/e60203377f9fb84a30773043da66560a39fc0e89/NeuralNetworkResearch/MAIS-O5/RELU-NONDETERMINISM.md)

**平方激活的全子集支持。** 在原点附近，$Z=\lim_{t\to\infty}e^{2\lambda t}\theta(t)$ 与初值的差为 $O(\|\theta(0)\|^2)$。因此参考方向上严格的谱阈值模式能传到一个正高斯质量开球的极限。对非空目标类集合 $S$，取 $u=v=\mathbf 1_{\{e\}}$，$w$ 为 $S$ 中所有不可约表示的特征标之和。写 $I_a=\mathbf 1_{\{a=e\}}$，门值 $(I_a+I_b)^2=I_a+I_b+2I_aI_b$。前两项对非平凡目标的配对为零，交叉项给出恰好在 $S$ 上正的权重。空集参考方向可选恒定输入和非恒定中心化输出，使 logits 只依赖 $c$。设 $k=|\operatorname{Irr}(G)|-1$，所有模式共享的充分上界为 $0<\varepsilon<2/(g\sqrt{2g+14}\sqrt{k})$。在该区间内避开 (a) 的例外阈值，极限分布对每个子集赋正质量。这里的见证位于最终参数趋零的吸引域，所记录的是消失 logits 的相对谱方向。[全子集构造与精确权重](https://github.com/nuodeng33/open-math-lean-studies/blob/e60203377f9fb84a30773043da66560a39fc0e89/NeuralNetworkResearch/MAIS-O5/QUADRATIC-SUPPORT.md)

## (c) 一个明确有限阈值的精确分布

将中心化 logits 按 $(a,b)$ 与 $c$ 展成矩阵，其秩至多为宽度 $m$。由 Schur 正交性，维数为 $d$ 的不可约表示的单位特征标目标有 $d^2$ 个相同的奇异值 $1/d$。核范数与算子范数的对偶性给出配对上界 $\sqrt m/d$，所以类权重满足 $b_{[\rho]}\le\sqrt{|[\rho]|m}/d$。在 $G=\mathrm{SL}_2(\mathbb F_{512})$ 中，上三角幺幂子群的非平凡权重在对角子群作用下至少有 $511$ 个。该幺幂子群的正规闭包为整个群，所以非平凡不可约表示的维数至少为 $511$。取 $m=1$、$\lambda=\tau=1$、$\varepsilon=1/200$，则 $\sqrt2/511<1/200$。两种激活在任意参数下的关键集都为空，故 $\mu_t(\{\varnothing\})=\mu_\infty(\{\varnothing\})=1$，其余质量为零。这个计算对应含阈值的一个明确参数元组。固定该群并在所有充分小的一般阈值上计算完整概率，仍是更强的问题。[秩界、群论与阈值计算](https://github.com/nuodeng33/open-math-lean-studies/blob/e60203377f9fb84a30773043da66560a39fc0e89/NeuralNetworkResearch/MAIS-O5/FINITE-CUTOFF-LAW.md)

## 证据范围

上述端点、动力学与概率论证来自固定提交中的经典证明。随附 Lean 核验证覆盖有限和谱界、峰值相关性与范数、给定轨迹公式后的标量屏障符号、有限面谱隙估计，以及给定权重收敛与阈值严格分离后的关键集稳定。复现入口与各项日志见 [README](README.md)。
