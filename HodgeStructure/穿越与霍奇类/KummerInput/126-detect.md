# 一条可观测的严格不等式迫使真实张量因子存在

固定[SpinAmplifier 102](../SpinAmplifier/102-products.md) 的两张射影 K3 曲面、匹配正三面及普通傅里叶–向井等价核 K，秩 $r\ge2$，等距 $\psi$。沿用该稿要求的两侧非零整原始方向，平方长度分别为 $\nu_X,\nu_Y$。特别地，K 的两侧切片全部稳定。下文用[同组 103 的实际迭代上界](../SpinAmplifier/103-growth.md)。

令 E 为 $X\times Y$ 上任意稳定射影超全纯普通向量丛。两侧点费写为 $a,b$，每秩去中心二陈的混合项为 $-\Gamma_T$，正三面倍率为 $\kappa$，记号同 [125](./125-normal.md)。定义
$$
             \Delta_K(E)=\operatorname{tr}(\psi^{-1}T)
                                -(2r+2)\kappa-a-b .
$$
它只需要两份每秩去中心二陈，不需要 E 的高次表，也不假设 E 本身是等价核。

**结论。** 如果 $\Delta_K(E)>0$，则 $2\le r\le4$，且有一份实际全纯分解
$$
               \boxed{ E \simeq \mathbb S_\lambda K\otimes E_0 .}
$$
这里 $\mathbb S_\lambda$ 是一个在 $\mathrm{SU}(r)$ 上非平凡不可约的 Schur 表示，$E_0$ 仍稳定且射影超全纯，允许秩一。特别地，输入是不等式，输出是一份真实因子。该结论只在已有 E 时给出其中的一份实现，不会凭空制造未给定的等价核。

## 一　真实共享和乐与实际分解

按[124](./124-holonomy.md)，K 的每一张切片射影和乐取全，故总射影和乐也是 $\mathrm{PU}(r)$。E 的总射影和乐李代数按 [125](./125-normal.md) 记为若干简单理想之和。看两份联络的联合闭射影和乐。其李代数投影到两边分别满。到 E 一侧投影的核若非零，必是整份 $\mathfrak{su}(r)$，故联合即直和。否则联合李代数是从 E 一侧到 $\mathfrak{su}(r)$ 的满同态的图，因而恰有一个简单理想等同于 K 的李代数。其余理想与 K 独立。

在图的情形，E 中对应的不可约因子是 $\mathfrak{su}(r)$ 的一个非平凡不可约表示。用所给李代数同构识别，不要求两边恰好用相同的基础表示。按最高权分类，存在一个分拆 $\lambda$，使 $\mathbb S_\lambda K$ 在该理想上给出这一表示。具体地，取末项为零、相邻差为该最高权的 Dynkin 标号。取 $\operatorname{Hom}(\mathbb S_\lambda K,E)$ 中由这个共同简单理想杀掉的子空间。它受完整联合和乐保持，因为该理想在联合李代数中正规、群连通、额外中心只作用为标量。于是给出平行的普通子丛 $E_0$。按不可约表示的张量分解，求值映射逐点为同构，得到所述全纯分解。剩余各理想的乘积表示不可约，故 $E_0$ 稳定，并保留射影超全纯性。

记 $\mathbb S_\lambda K$ 相对 K 的每秩二陈倍率为 c，即 [118](./118-schur.md) 的正数。其三项数据为
$$
            (a_\lambda,b_\lambda,T_\lambda)=(c,c,c\psi/r).
$$
故
$$
       \Delta_K(\mathbb S_\lambda K)=(20/r-4)c.                     \tag{1}
$$
若没有共同因子，记 $c=0$，$E_0=E$。以下证明 $\Delta_K(E_0)\le0$。这与 (1) 一起既给出结论，又给出量化下界 $c\ge\Delta_K(E)/(20/r-4)$。

## 二　不共享的因子和不同的幂次

固定 $E_0$ 的一个简单理想。用 $a_0,b_0,T_0,\kappa_0$ 表它对总表的贡献。纯一侧因子的 $T_0,\kappa_0$ 均为零，结论直接成立。以下设它是混合因子，因此三数 $a_0,b_0,\kappa_0$ 都为正。

以 $\theta$ 表这个理想的最高根，$d=1,2,\dots$。在其伴随丛的第 d 张量幂内取由最高根向量的 d 次纯张量生成的不可约分量，记 $G_d$。这是中心为零的普通丛，其数据为
$$
       (q a_0,q b_0,q T_0),\qquad q=q(d)\asymp d^2 .
$$
确实，每秩迹型之比为 Casimir 特征值之比。分子与 $(d\theta,d\theta+2\rho)$ 成正比，分母对应于该固定理想在 E 上的固定非平凡表示，见 [124 第二节](./124-holonomy.md)。另一方面，若 $[Z(G_d)]_{4,4}=B_d p_Xp_Y$，则
$$
                  e_d=B_d-q^2a_0 b_0=O(d^4).
$$
这是因为张量幂的酉曲率是 d 份曲率之和，算子范数至多增长为 d 倍，平行直和项不增加该界。八次陈表用四次矩阵乘积，除以秩的迹受算子范数控制。这里没有使用 $G_d$ 的秩的上界。

另一侧取 $n=rd^2$，将 K 的第 n 对称幂张一条线使中心为零，令结果为 $F_d$，线可取 $(\det K)^{-d^2}$。按 [118](./118-schur.md)，有
$$
 \begin{gathered}
 p=n(n+r)/(r+1)\asymp d^4,\qquad
       (a_F,b_F,T_F)=(p,p,p\psi/r),\\
 e_F=[Z(F_d)]_{4,4}/(p_Xp_Y)-p^2
              =p^2/r^2+2p(p-1)/r .
 \end{gathered}                                                   \tag{2}
$$

两份丛的张量满足 SpinAmplifier 103 对主核的假设，特别是两个方向上一般切片都简单。为看清联合和乐，可以对普通零中心联络
$\operatorname{End}K\oplus\operatorname{End}E_0$
应用 125 第一节。它忠实表示联合射影和乐，两个因子各自的标量问题全部消失。所取混合因子与 K 在总李代数中是两份独立简单理想，在两侧一般切片中都出现。因此一般切片同样投满它们的直和。两份非平凡不可约表示的外张量积不可约，这给所需的切片简单性。

## 三　由迭代上界提取交叉项

主核 $F_d\otimes G_d$ 的两侧点费是 $p+qa_0,p+qb_0$，正向倍率为 $p/r+q\kappa_0$。其最高项扣去两侧点费乘积后恰为
$$
           e_F+e_d+\frac{pq}{r}\operatorname{tr}(\psi^{-1}T_0),
$$
因为两份交型对偶张量的顶次配对为相应复合的迹。依 [SpinAmplifier 103](../SpinAmplifier/103-growth.md) 的上界及算术几何平均，
$$
\begin{aligned}
 e_F+e_d+\frac{pq}{r}\operatorname{tr}(\psi^{-1}T_0)
 &\le \left(\frac p r+q\kappa_0\right)^2\\
 &\quad+\left(\frac p r+q\kappa_0\right)
           \left(2p+q(a_0+b_0)+\frac{\nu_X+\nu_Y}{2}\right).
\end{aligned}
$$
扣去 (2) 的精确式，除以 $pq/r$。因为 $q\to\infty,\ q/p\to0,\ e_d/(pq)\to0$，得到
$$
             \operatorname{tr}(\psi^{-1}T_0)
                      \le (2r+2)\kappa_0+a_0+b_0 .
$$
这里只对每个有限 d 的真实不等式取极限。对 $E_0$ 的各因子相加即证所需。秩一时没有非交换简单因子，三项数据直接全零。

## 四　有限族的同时提取

若有若干份满足同一几何条件的参照核 $K_i$，并且两两在联合射影和乐中独立，则每个使 $\Delta_{K_i}(E)>0$ 的指标都强迫一个不同的简单理想。否则两个参照核会经过 E 的同一理想形成图，与独立性矛盾。按第一节同时取这些理想的不变 Hom 便得
$$
      E\simeq E_{\rm rest}\otimes
                     \bigotimes_{\Delta_{K_i}(E)>0}
                                    \mathbb S_{\lambda_i}K_i .
$$
每个非平凡因子的秩至少为相应的 $r_i$，这也由 $\mathfrak{su}(r_i)$ 非平凡表示的微分单射及维数比较直接看出。因此
$$
     \prod_{\Delta_{K_i}(E)>0}r_i\le\operatorname{rk}E,
 \qquad
     \sum_{\Delta_{K_i}(E)>0}
         \max\left(1,\frac{\Delta_{K_i}(E)}{20/r_i-4}\right)
                             \le\min(a,b) .
$$
末式还用了 [118](./118-schur.md) 的 $c\ge1$ 以及各剩余点费用非负。参照核的标记若两两不同，则由 [124 第三节](./124-holonomy.md) 知道所需的独立性。在固定 E 上即使允许任意多的不同标记，也只能有有限多条严格超标。
