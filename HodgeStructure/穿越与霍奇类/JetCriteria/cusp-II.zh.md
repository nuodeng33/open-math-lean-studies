# 尖点整核（二）所有固定挠元均由尖点线丛与原簇丛的外积给出

**工作手证，待复核。** 沿 [I](./cusp-I.zh.md)。写
$$
             L_\Lambda=\sum_{\lambda\in\Lambda}\mathbb Z\lambda\subset k ,
             \qquad h=\operatorname{rk}_{\mathbb Z} L_\Lambda .
$$
在 $T_k$ 上取线丛 $P_a$，先在正规化与尖点上各取平凡丛，再沿导子 $2o$ 以 $1+at$ 粘合，其中 $a\in k$。记 $l(a)=[P_a]-1$。以下允许统一反向选择粘合。对每个正整数 $m$ 有自然同构
$$
    \boxed{\quad
      D_\mathbb C[m]^G \simeq
           (L_\Lambda\otimes_{\mathbb Z}\Gamma_k)/
                                  m(L_\Lambda\otimes_{\mathbb Z}\Gamma_k).
            \quad}                                                  \tag{1}
$$
从右往左的箭头真的是丛的外积
$$
        \lambda\otimes\operatorname{ch}_{HH}(F)
                        \ \longmapsto\ F\boxtimes l(\lambda/m) ,
               \qquad F\in K_0(X_0),\ \lambda\in L_\Lambda.           \tag{2}
$$
右边的 $G$ 固定性由整丛定义在 $k$ 上可见。若忽略 (2) 的具体箭头，(1) 的同构本身只需上一页的商公式。

## 一　整格

把
$$
                 V_k=\bigoplus_p H^p(X_0,\Omega^p_{X_0/k})
$$
按 $1/p!$ 归一的 HKR 使用。记 $A^p$ 为 $X$ 余维 $p$ 的有理代数循环类在有理上同调中的像，$a_p=\dim_{\mathbb Q} A^p$。采用 Chern 的 Tate 归一化，在比较同构下，$\Gamma_k$ 给出 $\bigoplus_p A^p$ 的一份满格。理由如下。

* $\Gamma_k$ 中的每一份都是丛的通常陈特征投到各对角型。用线丛 $d\log$ 公式以及旗丛的分裂原理即可。每一余维 $p$ 的分母都可用 $p!$ 清除，所以其像是有限秩自由阿贝尔群。
* [光滑射影簇的有理 Chow 陈特征同构](https://stacks.math.columbia.edu/tag/0FEX)给出循环类的全体有理张成。任一在 $X$ 上给出的丛也可在连通的 $k$ 上有限型基内铺开，向一枚 $k$ 点取值，所给贝蒂陈特征不变。事实上先在一份有限生成子代数上取模型，并缩小至丛定义好。该整基因 $k$ 代数闭而几何整，复化后连通，在固定 $X$ 上连续丛族给出的拓扑陈特征恒定。因此仅用 $k$ 模型已经取得整个要求的格像。

$\Gamma_k$ 的任意整基在扩到 $\mathbb C$ 后仍线性独立。因为其像是在有理贝蒂空间中独立的一组向量，各个余维统一的 Tate 因子只是在复化后作可逆线性变换。故乘法映射
$$
               L_\Lambda\otimes_{\mathbb Z}\Gamma_k
                   \longrightarrow V_k
$$
单射，像即 $L_\Lambda\Gamma_k$。由 I，$D_\mathbb C[m]^G=D_k[m]$。$HN_0$ 是有理向量空间，故 $D_k[m]=C_k[m]$。用 $V_k$ 无挠且可除，商 $V_k/L_\Lambda\Gamma_k$ 的 $m$ 挠正是 $\frac1m L_\Lambda\Gamma_k/L_\Lambda\Gamma_k$。于是 (1) 成立，特别该群为
$$
                       (\mathbb Z/m)^{\,h\sum_p a_p}.
$$

## 二　只需先在一个点上确定符号

此节取 $X_0$ 为一点。导子方块沿 $B_k/(t^2)$ 粘合，给
$$
         \operatorname{Pic} T_k=
               (k[t]/(t^2))^\times/(k^\times\cdot B_k^\times)
                      \ \simeq\ k/L_\Lambda .
$$
因为 $B_k$ 是主理想环，单位除常数外由各 $1+\lambda t$ 的整次幂生成。映射把 $1+at$ 送至 $a$。仿射曲线上的秩至少二的丛能逐次分出平凡直和项，最后剩行列式。可直接用有限份全局生成元的线性组合，逐次选取在每一点都非零的截面，因秩大于一且底维一。故行列式将秩零群等同于 Picard 群，$a\mapsto l(a)$ 是加法映射。

先令 $\Lambda=\varnothing$。W1398 给出的 $C_k\simeq k$ 已嵌入 $D_k=\operatorname{Pic} T_k\simeq k$，且两种坐标都在 $t\mapsto c t$ 下乘以 $c$，$c\in k^\times$。所以此嵌入的换算因子是一个非零常数。再取 $\Lambda=\{1\}$。由 W1398 的限制公式和本节 Picard 计算，从未删点的两侧到删点后，核分别为各自坐标中的 $\mathbb Z$，而删点后 $C_k$ 仍嵌入 $D_k$。于是上述常数将 $\mathbb Z$ 恰送到 $\mathbb Z$，只能为 $\pm1$。选定粘合号使为正一。对其它 $\Lambda$ 也由限制得同一方向。

## 三　乘原簇上的任意类

任取 $F\in K_0(X_0)$。在 W1398 的同伦拉回方块中外乘 $F$。在 $K$ 侧为通常外乘，在负循环一侧为外乘 $\operatorname{ch}^-(F)$。两者与方块及其边界相容。这只须在拉回后用陈特征的乘法性，或把张量一份固定丛看成与限制函子交换的完美复形函子。对于第二节的 $l(a)$，未取商前的负循环一次代表是 $B_{\rm Connes}(at)$。与 $\operatorname{ch}^-(F)$ 外乘后取 W1398 的 $J$，给出
$$
                         a\,\operatorname{ch}_{HH}(F)
$$
因为忘到 Hochschild 后 $d(at)$ 只在 $dt$ 方向留下 $a$，而 $F$ 的微分没有 $t$。因此 $F\boxtimes l(a)$ 在 I 的商模型中就是这份元素的像。令 $a=\lambda/m$ 得到 (2)。这些计算没有把光滑簇的一枚有理陈特征原像当成整丛，所有模 $m$ 的比较先在实际整格 $\Gamma_k$ 上完成。

还可以只取一张环路。$\Lambda=\{1\}$ 时，对任意正整数 $m$，自然加法映射
$$
                K_0(X_0)\longrightarrow D_k[m],\qquad
                         F\mapsto F\boxtimes l(1/m)
$$
满，核恰为 $\{F:\operatorname{ch}_{HH}(F)\in m\Gamma_k\}$。因陈特征有乘法性，这个核是理想。故 $D_k[m]$ 还可按这份满射赋予带单位的商环结构。这里的乘法是从原簇传来的，不能用尖点上的原乘法替代，后者在这些外积间为零，因为曲线上的秩零类相乘为零。
