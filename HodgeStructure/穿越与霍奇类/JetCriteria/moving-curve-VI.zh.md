# 移动曲线六　预先固定一个全由整代数曲线组成的参数空间

沿[第一份](./moving-curve-I.zh.md)及[第二份](./moving-curve-II.zh.md)的约定，$X$ 为光滑连通复射影 $n$ 维簇，$n\ge2$，$L$ 很丰沛。记 $r=2n$。本页固定一张参数空间。下一步将用有理霍奇输入真正造出到这张空间的光滑映射，控制其反全纯导数。这里不把光滑映射当作代数映射。

## 一　一张大的开部

取充分大的固定整数 $b$，
$$
       F_b=\big(H^0(X,L^b)^\vee\big)^{\oplus(n+2)},
        \qquad G=\operatorname{Gr}_{\rm quot}(r,F_b).
$$
记 $Q$ 为秩 $r$ 的万有商。每份商等价于给出 $L^b$ 扭的 $r$ 行 $n+2$ 列矩阵到换标架，要求全部系数张满行空间。于是 $X\times G$ 上有规范箭头
$$
                     \mathcal O^{n+2}\longrightarrow L^b\boxtimes Q .
$$
有 Zariski 开子集 $U\subset G$，补集复余维至少 $n+1$，使该箭头在 $X\times U$ 中的秩亏概形 $\mathscr C$ 平坦于 $U$，每根几何纤维都是整曲线。

确实，先在全部矩阵的仿射空间上算。第一份第一节的坏喷射在定点处余维严格大于 $2n$，在 $X$ 上投影后余维严格大于 $n$。在互异 $n+1$ 点同时奇异的关联投影后余维至少 $(n+1)^2-n(n+1)=n+1$。

取坏集闭包不增加维数，再在系数满秩开部上按 $\mathrm{GL}_r$ 取商，余维保持。故固定好 $b$ 后即同时有前两份所需的奇异长度界、分解和对偶化层分离，全部闭纤维均整。秩亏处处有预期余维，按第二份第三节得平坦及全部几何点结论。$b$ 还可任意增大，后面仅在开始时要求 $\dim F_b$ 大于某个固定常数。

## 二　逐份取到真曲线

由极大子式的退化公式，
$$
   [\mathscr C]
       = c_{n-1}(L^b\boxtimes Q)
       =\sum_{p=0}^{n-1}
       \binom{r-p}{n-1-p} b^{n-1-p} L^{n-1-p}\boxtimes c_p(Q).          \tag{1}
$$
这里右边 $L$ 表第一陈类。也可依[第三份](./moving-curve-III.zh.md)在 $X\times U\times\mathbf P^{n+1}$ 上按核列取顶陈类。因全部矩阵取值在标架丛上满，较低秩的退化层有预期余维，非主层不多出顶维分量。

给任一光滑映射 $\phi:X(\mathbf C)\to U(\mathbf C)$，可沿第二因子取回上述整份 Betti 类。其第 $p$ 项给
$$
 \operatorname{pr}_{2*}\left( (1\times\phi)^*[\mathscr C]\,
                         \operatorname{pr}_1^*L^{p+1}\right)
       =\binom{r-p}{n-1-p} b^{n-1-p}\deg_L(X)\ c_p(\phi^*Q).
                                                                         \tag{2}
$$

这里无须预设 $1\times\phi$ 横截。即使只按取回上同调类计算，每个参数点对应的对象已真正是 $X$ 上的一条整代数曲线。若 $\phi$ 代数，由平坦换底可用实际代数曲线族的基本类。

更强地，$\phi^*:H^*(U,\mathbf Q)\to H^*(X,\mathbf Q)$ 在所有次数都是混合霍奇结构态射，充要为 $\phi^*c_j(Q)$ 对所有 $j$ 是霍奇类。因 $\operatorname{codim}(G-U)\ge n+1$，带支撑对偶给 $H^i(G)\simeq H^i(U)$ 对 $i\le 2n$ 成立，这是自然的混合霍奇同构。在此范围 Grassmannian 的环由万有商陈类生成；高于此范围目标已为零。

## 三　统一的有理输入

给 $1\le p<n$ 及 $0\ne\alpha\in H^{2p}(X,\mathbf Q)$。可取光滑复丛 $V$，秩 $r$，满足
$$
                 \operatorname{ch}(V)=r+a\alpha,\qquad a\in\mathbf Z_{>0}.
                                                                         \tag{3}
$$
确实拓扑 $K^0$ 的有理陈特征同构先给秩零的有理虚类。清分母后加秩 $r$ 的平凡丛。把负部补成平凡丛，再从正部逐次去平凡线，最后一步在秩 $r+1$ 取无零截面，因 $2(r+1)>2n$ 可以做到。

若 $\alpha$ 为霍奇类，一切 $V\otimes L^k$ 的陈类都是霍奇类。任一 $\phi_k$ 使 $\phi_k^*Q\simeq V\otimes L^k$，都在 (2) 经

$$
            c_p(V\otimes L^k)
             =\binom rp k^p L^p+(-1)^{p-1}(p-1)!\,a\alpha               \tag{4}
$$
取回所给类。等式由 Newton 恒等式及张线丛公式。这种归一化使 $\alpha$ 的系数与 $k$ 无关。更一般，若要同一枚 $\phi_k$ 标记每个余维中的一份 $\alpha_i$，只要将 (3) 右边换作 $r+a\sum_i\alpha_i$。此时从 (2) 按次数读出诸 $c_i$，对 $\operatorname{ch}(\phi_k^*Q)$ 乘 $\exp(-kL)$ 后即逐项取回，容许低次交叉项。
