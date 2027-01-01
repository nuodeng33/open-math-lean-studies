# 尖点的双核如何恰好识别有理霍奇方向

沿[251](./251-elliptic-column.zh.md)记号，取 $\lambda\in\mathbb C$ 超越 $F$，令 $\alpha\in H^{2p}(X,\mathbb Q)(p)$ 为有理霍奇类，仍以同一字母表示其普通 de Rham 的 $(p,p)$ 坐标。则
$$
       \alpha\text{ 代数}
          \quad\Longleftrightarrow\quad
        \alpha\otimes d\log_{\mathbb C/F}\lambda
                       \in\rho_p J\operatorname{ch}^{-}K_1(YU).       \tag{1}
$$
正向已由 251 给出。反向可取 $\mathbb C$ 线性泛函将 $d\log\lambda$ 送一，因为超越性确保它非零。于是 $\alpha$ 是代数类的复线性组合。贝蒂有理且取同一次 Tate 归一化，故在有限维有理向量空间中由标量扩张忠实性降为有理代数类。整张等式 251 (1) 已使右端成为有理向量空间，因而只要求目标的某个非零整数倍进入，结果也相同。

## 1. 代数数模型上的真实整类

若 $X$ 已有 $k$ 模型，令 $F=k$。则
$$
             v=\alpha\otimes \nu\otimes d\log_{\mathbb C/k}\lambda
                                \ \in HH_0(Y/k)
$$
可按该模型直接放入唯一的纯分项。令 $\Delta_\alpha$ 为 [245](./245-cusp-many.zh.md) 式 (2) 中它给出的实际整 $K_0(YT)$ 类。具体可选取 $g\in\mathcal O(U)$ 在 $P$ 处一阶截断等于 $t$，对 $\mathcal B(g v)$ 取相对边界再作整比较，忘掉平凡化即得。它在 $YU$ 与绝对 $HN_0$ 同时为零。

有三重等价
$$
     \alpha\text{ 代数}
          \quad\Longleftrightarrow\quad \Delta_\alpha=0
          \quad\Longleftrightarrow\quad \Delta_\alpha\text{ 是挠元}.     \tag{2}
$$
右到左由 (1) 已知。左到中需保证全部无关列也为零。先由铺展将所需循环换成 $k$ 上的同调代表，再用光滑簇的有理陈特征同构取 $k$ 上一枚虚类，其普通陈特征只有给定一项。它的绝对陈特征也只在这一纯分项，因取自 $k$ 模型。乘上同样在 $k$ 上的对角结构层，后者只有一次陈特征，因为椭圆曲线的切丛平凡，故对角自交为零。只要再乘标量单位，沿 $E_2$ 取一次 $dt$ 项，即恰好留下 $v$，分母由开根吸收。按 245 式 (2) 就得 $\Delta_\alpha=0$。

若 $X$ 没有指定 $k$ 模型，则 (1) 仍然成立，但字面上把任意 $\alpha$ 放入上述纯分项需要额外理由。这里没有假设所有普通霍奇类都自动具有绝对形式提升。

## 2. 一个真正可区分的例子

取 $X$ 为点，$p=0$，于是 $Y=E_1$。归一化 $U=E_2\setminus\{O\}$ 只有常数单位，但取自 $K_1(YU)$ 的绝对一次读数恰给
$$
                  \nu\otimes(\mathcal D_k+i\mathcal D_k).
$$
确实 $\mathcal O_U^\times=\mathbb C^\times$，而此时 $V_Y$ 只有零次、普通一次和一次基域微分三类分项。前两项在该读数中由主册 1408 为零，后一项由 251 计算。与归一化为 $\mathbb A^1$ 的同一普通尖点相比，一整份非零方向被消去。这说明普通微分与绝对微分在这个问题中必须分开。
