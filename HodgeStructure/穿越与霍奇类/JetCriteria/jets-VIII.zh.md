# 厚化检验 VIII　W1252–1255 复核及按次数选择较薄层

本页对应 W1252–1255 的绝对微分比较。没有发现整 K 核的证明缺口。尤其需要 W1253–1254 的全部交集，而非只看约化层和绝对陈特征的联合像。

## 一　逐项复核

设 $A=\Omega_{X/\mathbb Q}^\bullet$，$G_b=A(\log D)(-bD)$，$D$ 为丰沛约化简单正规交叉除子。设 $N$ 为 W1252 中使所有 $G_N^j$ 在 $q<n$ 消失的数。

1. 在一次只调整一个分支指数的商上，法向 Euler 场的收缩与外微分的反交换子为该分支的正指数。可局部用 $\mathbb C$ 上的 étale 坐标核验。Euler 场是 $\mathbb C$ 线性向量场，故在 $\mathbb C/\mathbb Q$ 的底形式上收缩为零；对沿其它方向的相对坐标和对数微分也给零。每个有限商均无上同调，故用导出逆极限处理完成是有效的。绝对层不要求有限秩。每一固定形式次数只有有限多份底过滤，且在有限仿射覆盖计算上同调时可与任意直和交换。
2. 低次过滤比较中，可取 $b>\max(ma,N)$，同时使用 $\operatorname{fib}(G_b\to\widehat G_b)$。完成项去低次有限商为严格零，故原稿所取相容零同伦成立。对 $m'\ge ma$ 已有 $G_{m'}^{<a}\subseteq L_m$，不需要 $ma+1$，因为零次普通函数没有对数损失，其余位置 $m(a-j)+1\le ma$。
3. W1253 的闭覆盖是有限的。$K^{\rm inf}$ 的 cdh 下降给交叉立方图的总纤维可缩，故 $K(mD,\Delta)\to HN(mD,\Delta)$ 确为整同伦群上的同构。交替限制的复形逐项由坐标单项式核验，$G_1^j$ 正好是全部分支限制的核，绝对底方向均可保留。低次商之差确实是 $(G_1^{<a}/L_m)[-1]$。权 $a\ge n$ 时相对零次 $HN$ 消失，因 $2a-1>n+a-2$。因此只需考虑 $1\le a<n$。这也避免在同伦极限中错误地把某一份抽象选择当作整提升。
4. W1254 在相对整群中扣掉来自 $\pi_1K_\Delta$ 的同一个边界，故遗忘到各普通层时均无损。剩余项恰可由 $HN(X,ND)$ 提起再统一消失。W1255 的 $N=4$ 对数消失可由 Euler 列和六次分支曲线 Serre 对偶直接得到。反向 $N=3$ 时一次对数形式的不消失见下一页。

## 二　一个只需检查到指定形式次数的单射

给定 $k=n+s$，$0\le s<a$。若 $m(a-s)\ge N$，则有
$$
             \mathbb H^k(K)\longrightarrow\mathbb H^k(L_m)
                                      \quad\text{单射}.                 \tag{1}
$$
因为 $L_m$ 到第 $s$ 项的截断可放入 $G_N^{\le s}$，合成是 $G_N$ 自身的投影。$G_N^{\ge s+1}$ 的第 $k$ 群为零。这里的 $K=\operatorname{fib}(A\to\widehat A)$，$L_m$ 沿 W1252 取。若在正在考察的分量中 $\mathbb H^k(F_X^a)\to\mathbb H^k(A)$ 也是单射，则立刻得到相应的 $\mathbb H^k(F_X^a)\to\mathbb H^k(F_m^a)$ 单射。在相对 $\mathbb C$ 的光滑射影源上，后一条件自动成立。在绝对 $\mathbb Q$ 上不能无条件省掉这项核对。

## 三　层间转移的按次数上界

本节把 $N$ 取成对一切 $b\ge N$ 都使 $G_b$ 只有第 $n$ 行的数，W1255 的 $N=4$ 就满足此加强。仍取 $k=n+s$，$0\le s\le a-2$。若
$$
  m'>m,\qquad m'\ge N,\qquad
  m'(a-s-1)\ \ge\ \max(N,m(a-s)+[s>0]),
$$
则有
$$
          \operatorname{im}\big(\mathbb H^k(F_{m'}^a)\to \mathbb H^k(F_m^a)\big)
             =\operatorname{im}\big(\mathbb H^k(F_X^a)\to \mathbb H^k(F_m^a)\big).
$$
此式直接对绝对过滤成立，无须第二节的额外单射条件。取 $b_j=\max(N,m(a-j)+[j>0])$，唯独把 $b_{s+1}$ 增加到 $b_s$。列 $b_j$ 非增，且
$$
        L_{m'}^j\ \subseteq\ G_{b_j}^j\ \subseteq\ L_m^j,\qquad j<a.
$$
中间各层以普通外微分组成复形 $C$。三份复形所涉从 $K$ 而来的箭头按第一节的同一大 $b$ 计算。因此 $P_{m'}^a\to P_m^a$ 经过 $\operatorname{fib}(K\to C)$。

只需验证 $K\to C$ 在第 $k$ 群满、第 $k+1$ 群单。可同时从 $G_B$ 出发，其中 $B$ 大于全部指数。$G_B$、$G_{b_s}$、$C$ 都只有第 $n$ 行，在位置 $s,s+1$，后两者的层和微分相同。第 $s$ 项的入边界也相同，因为 $s>0$ 时
$$
           H^n(G_{b_{s-1}}^{s-1})\twoheadrightarrow
                                  H^n(G_{b_s}^{s-1})
$$
由商层支撑维数小于 $n$ 得到。于是第 $k$ 群与 $G_{b_s}$ 的相同，在第 $k+1$ 群中来自 $G_{b_s}$ 的闭元若在 $C$ 内成了边界，也已在 $G_{b_s}$ 内成为边界。合成从同一份 $G_B$ 而来，与上述两个位置的比较完全相容。故 $\mathbb H^{k+1}(\operatorname{fib}(K\to C))=0$，证毕。
