# 194　给总阶限制一份在奇异支撑上仍有定义的有限复形

在[192 第三节](./192-class.md)的标架丛 $\widehat X$ 上工作。二十一枚或一般 c 枚完全交方程由标架变成全局函数 $u_1,\ldots,u_c$，纤维缩放权为一。以 $\widehat W,\widehat Z,\widehat U$ 表示相应的拉回。记 $\mathcal P=\Omega^1_{\widehat X}$，令 E 为带有基 $e_1,\ldots,e_c$ 的秩 c 平凡丛，每枚基的缩放权均为一。

给正整数 r。我们构造有限局部自由复形 $\mathcal C_r$，放在非正上同调次数，有自然映射到零次的局部上同调层
$$
           \mathcal C_r\longrightarrow
                  \mathcal H^c_{\widehat W}
                              (\Omega^{c-1}_{\widehat X}).          \tag{1}
$$

在 $\widehat U$ 上，复形只有零次上同调，(1) 诱导单射，像就是[193](./193-jet.md)中 $|\nu|+|J|+1\le r$ 的项构成的子层。

## 一　有限个分母

对 $k\ge0$，令 $M_k$ 为以 $T_\nu$ 为基的自由层，$\nu\ge0,\ |\nu|\le k$。其权为 $-c-|\nu|$。令 $N_i T_\nu=T_{\nu-e_i}$，出现负下标时为零。用交换算子 $u_i-N_i$ 在 $M_k$ 上做 Koszul 复形
$$
               K_k^{-a}=M_k\otimes\bigwedge^a E .
$$
k 为负则整份取零。

按 $|\nu|$ 递增过滤，分次上就是普通 u 的 Koszul 复形。故只有零次上同调，记为 $D_k$，且各 $D_k\to D_{k+1}$ 单射，逐层商为相应数目的 $\mathcal O_{\widehat W}$。送
$$
                   T_\nu\longmapsto
                       \left[\frac{1}{\prod_i u_i^{1+\nu_i}}\right]
$$
定义到 $\mathcal H^c_{\widehat W}(\mathcal O_{\widehat X})$ 的映射，因为 Čech 商中分子多一枚 $u_i$ 正等于下标降一。在光滑法向坐标处，这些像就是具有 $|\nu|\le k$ 的全部有限分母项，且给单射。可在局部环的完备化中按 Laurent 负幂逐项检查，再用忠实平坦性。

## 二　法向微分与环境微分

引入另一组生成元，仍以 E 记录，对应形式的 $du_i$。取标号
$$
            a,s,p,j\ge0,\qquad s+p+j=c-1,\qquad k=r-1-s-p .
$$
总复形在次数 $-a-s$ 的相应项为
$$
           K_k^{-a}\otimes\operatorname{Sym}^s E
                   \otimes\Omega^p_{\widehat X}
                   \otimes\bigwedge^j E .                          \tag{2}
$$
第一方向如上节。第二方向是把对称幂中的一枚 $e_i$ 取出，按重数求和，外乘
$$
                           du_i-e_i\in \mathcal P\oplus E .
$$
外乘按 $\bigwedge(\mathcal P\oplus E)$ 的通常符号。

取 $du_i$ 项时 p 增一、s 减一，k 不变。取 $-e_i$ 时 j 增一、s 减一，k 增一，此处用自然包含 $K_k\to K_{k+1}$。这两项组成的微分平方为零，且与第一方向交换，故按通常总复形符号即可。全部映射权为零。

在总次数零，把 $T_\nu$ 送入第一节分式，把最后一个 E 的每个 $e_i$ 换成 $du_i$。这个操作消去两个方向的边界，正给 (1)。

## 三　在光滑开部检验精确性

先计算第一方向，只剩 $D_k$。在 $\widehat U$ 上 $\widehat W$ 光滑，沿其局部邻域 $\mathcal P$ 有 $du_i$ 张成的秩 c 直和项，记余项为 Q。按 $s+p$ 递增过滤，第二方向在分次上只剩外乘 $du_i$，且 j 与 k 固定。

这是分次对称代数的 Koszul 微分。它在 $s>0$ 正合，在 $s=0$ 只留 Q 的相应外幂。可按 Q 的外次数逐项看剩余的法向微分次数 l。对称变量微分再与对应 $du_i$ 外乘，和对称变量乘法再与 $du_i$ 收缩，两者的反交换子为 $s+l$。只要此数为正，即可除去，仍适用于系数 $D_k$。

因此没有负次上同调。在零次也可直接看，含 $du_i$ 的环境微分可由关系换到 E 的外幂位置，保证允许的总阶不会提高。局部代表便可全写成
$$
          \bigoplus_{p+j=c-1} D_{r-1-p}
                        \otimes\bigwedge^p Q\otimes\bigwedge^j E .
$$
这些项的像在坐标中线性独立，第一节的分母计算给出所称的像。

此外，这份子层在 $\widehat U$ 上是否包含一个给定的全局局部上同调截面，只须到 $\widehat Y$ 的泛点检查。因为更高的某个有限 r 就能容纳这截面，在两份不同上界之间的逐层商是光滑支撑上的局部自由层。局部可以逐个看 $D_k/D_{k-1}$。故商截面若在泛点为零，便处处为零。有限 r 的存在按有限开覆盖及每个局部分式的有限分母取得。

## 四　每个位置的缩放权

若 (2) 内用一枚 $T_\nu$，除环境微分之外的全部符号的权为
$$
           -c-|\nu|+a+s+j=-(1+p+|\nu|-a).
$$
故取纤维权零需环境微分的权恰为
$$
        l=1+p+|\nu|-a\le r-(a+s) .                                \tag{3}
$$
这里用了 $|\nu|\le r-1-s-p$。这个界把分歧指数和需要估计的支撑上同调联系起来。
