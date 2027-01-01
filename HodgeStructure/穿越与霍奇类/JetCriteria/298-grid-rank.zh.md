# 298　把可分离的环面簇数从线性提高到次数的母维数次方

**工作手证。** 沿 [289](./289-two-incidence.zh.md) 及 [294](./294-orthogonal-sheets.zh.md) 第一节，保留任意有限态射 $\pi:F^N\to A\hookrightarrow\mathbb P^M$，不限制 $G$ 的表示或 $n=N-c>0$ 的奇偶。以下只需 $d_i\ge3$，另有本页给出的插值条件。不再对第 $k$ 槽要求每份方程次数至少 $k-1$。

固定环境线性一般投影 $\rho:A\to\mathbb P^N$，它是有限态射。记 $f=\rho\pi$，取固定整数 $D_0$ 使 $f_*K_F(D_0)$ 全局生成。把 $N$ 个位置分成 $c$ 个非空组 $J_i$，取每个位置一个正整数 $s_j$，令
$$
 R=(\deg A)\prod_{j=1}^N s_j,\qquad
 \sum_{j\in J_i}s_j\le d_i,\qquad
 D_0+\sum_{j=1}^N(s_j-1)\le \sum_{i=1}^c d_i.                      \tag{1}
$$
记平展开部上一枚完整 $\pi$ 纤维为 $\Omega$，置换群为 $G$，系数代数为 $E=\operatorname{End}_{\mathbb Q[G]}\mathbb Q[\Omega]$。则在同一份光滑参数处，有 $E_\mathbb C$ 等变满射
$$
       V^{n,0}\twoheadrightarrow \mathbb C[\Omega]^{\oplus R},
          \qquad
       V^{0,n}\twoheadrightarrow \mathbb C[\Omega]^{\oplus R}.          \tag{2}
$$
这也保证 295 的跨侧算子对全部 $l\le R$ 在这两个极端张量幂上分别线性无关，**仅指跨侧算子本身**，还未判定其它单值算子是否都由配对产生。

## 一　把同一批线性因子重复用于许多点

在 $\mathbb P^N$ 的一个仿射图中，以 $z_1,\ldots,z_N$ 为坐标。第 $j$ 个轴上取 $s_j$ 个一般互异位置组成集合 $T_j$。可保证网格内全部点均在 $\rho$、$f$ 及所需分离条件的共同平展开部，因为每个组合点都可一般移动，且只需剔除有限多个真闭条件。故在 $A$ 上共得 $R$ 个分离的光滑像点。每点上方再取全部 $\pi$ 分支。

在第 $i$ 份方程中使用
$$
             \prod_{j\in J_i}\prod_{a\in T_j}(z_j-a).
$$
这些 $z_j$ 来自环境线性投影，补齐到次数 $d_i$，再减去一枚小参数乘任意一般同次齐次式。靠近每个格点时，每轴只有一枚因子消失，所有其它因子都是单位。故按 [290](./290-branch-tori.zh.md) 仍能取同时局部坐标，使每组各自变成非空坐标乘积等于参数。得到 $R$ 簇实环面及其所有分支提升。

各格点的全分支中心处典范截面可独立给值。事实上由 $f_*K_F(D_0)$ 全局生成，在一枚格点上可任取全部中心值，再乘各轴的一元 Lagrange 插值基函数的积，令其它格点处的值全零。所用次数为 $\sum (s_j-1)$，由 (1) 可补齐到所需总次。经 290 的留数计算，环面评价即给 (2) 的满射。

## 二　每个重数空间的同时下界

按 [294](./294-orthogonal-sheets.zh.md) 的轨道矩阵约定，行是目标，列是来源。由 290 式 (2)，每一簇是轨道矩阵的标准作用，簇之间可沿平展开部的路径识别，不同路径只相差 $G$ 的作用，故保持 $E$ 作用。这给出两个满射的等变性，也给出 [295](./295-through-separation.zh.md) §二所需的全部条件。在此没有使用多于两点的关联。

把复置换空间和变动部分分解为
$$
     \mathbb C[\Omega]=\bigoplus_\nu \rho_\nu\otimes E_\nu,\qquad
     E_\mathbb C=\prod_\nu\operatorname{End}(E_\nu),\qquad
     V_\mathbb C=\bigoplus_\nu E_\nu\otimes M_\nu ,
$$
$\rho_\nu$ 遍历实际出现的两两不同的不可约群表示，$M_\nu$ 为重数。因 $E$ 中各对应保型，每个 $E_\nu$ 看成纯 $(0,0)$，型分解取在 $M_\nu$ 上。由 (2) 即得
$$
    \dim M_\nu^{n,0},\ \dim M_\nu^{0,n}\ \ge R\dim\rho_\nu,
            \qquad \dim M_\nu\ge2R\dim\rho_\nu.                       \tag{3}
$$
特别没有任何矩阵块被消去。平坦轨道矩阵恒保型，故这些维数沿连通开参数都相同。

若每个 $d_i\ge d$，令各组大小相差至多一，统一取 $s_j=\lfloor d/(2\lceil N/c\rceil)\rfloor$，则 $d$ 充分大时满足 (1)，$R$ 与 $d^N$ 同阶。
