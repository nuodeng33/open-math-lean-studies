# 一个一般线性投影同时保留所有本原方向，任意删底后仍单射

设 $X$ 光滑连通复射影，$\dim X=2n=m$，$n\ge1$，$H$ 很丰沛，$h=c_1(H)$。给 $d$ 充分大，在 $H^0(X,H^d)$ 中取 $n+1$ 份很一般截面 $a_0,\ldots,a_n$。记
$$
      b:\widetilde X=\operatorname{Bl}_\Gamma X\to X,\quad
      f:\widetilde X\longrightarrow S=\mathbb P^n,
        \qquad \Gamma=\{a_0=\cdots=a_n=0\}.
$$
$\Gamma$ 光滑、维数 $n-1$，$f$ 解消有理映射 $[a_0:\cdots:a_n]$。写
$$
         P_X=\ker(h:H^{2n}(X,\mathbb Q)\to H^{2n+2}(X,\mathbb Q)).
$$
以下为第 65–67 页方法的一个直接几何应用，仍为手证。

## 1　任意真闭参数集上的消失

对任一真闭 $D\subset S$，
$$
                    b^*P_X|_{f^{-1}D}=0.                           \tag{1}
$$
令 $\mathcal Q$ 是射影空间上秩 $n$ 的标准商丛。在 $X\times S$ 上取
$H^d\boxtimes\mathcal Q$ 的截面，值为 $(a_0(x),\ldots,a_n(x))\bmod s$。零集正是 $\widetilde X$，由基轴旁这 $n+1$ 份局部正则参数的吹起坐标可见。每个固定 $s$，从 $a$ 到 $n$ 份实际方程仍满射。故第 67 页第 1 节的射流估计照旧，所有纤维纯维 $n$。

不横截纤维处以 $H^d\boxtimes\mathcal Q$ 代替分裂丛取标记梯度核直线，按第 62 页取函数值和收缩梯度的商丛。辅助空间维数与丛秩之差仍为 $n-1$，见证点以外的取值仍独立。因此第 66 页论证适用。该证明末项的乘积改为
$$
       c_n(H^d\boxtimes\mathcal Q)
          =\sum_{i=0}^n(dh)^{n-i}c_i(\mathcal Q),\qquad
                         c_i(\mathcal Q)=\eta^i,\quad
                 \eta=c_1(\mathcal O_S(1)).
$$
在维数小于 $n$ 的辅助参数纤维上，只有含 $h$ 的项可能非零。

任意 $D$ 的其余部分按第 67 页第 2、3 节原样归纳。只须在底的一张仿射图把 $\mathcal Q$ 平凡化。固定 $s$ 时向全部方程满，故联合切向量余核仍至多 $n-\dim D$。用第 65 页的相同次数版。最后用上式的顶陈类替代乘积即证 (1)。整个归纳分层保持所有 $D$ 可在给出投影后再选。

## 2　互补的开集上每个本原方向仍在

给任何非空 Zariski 开集 $U\subset S$，令 $\widetilde X_U=f^{-1}U$。有
$$
 \boxed{\quad P_X\xrightarrow{\,b^*\,}H^{2n}(\widetilde X_U,\mathbb Q)
                                  \text{ 单射}.\quad}              \tag{2}
$$
若某一 $\alpha$ 限到开部为零，则 $b^*\alpha$ 的对偶同调类来自 $f^{-1}(S\setminus U)$。由 (1) 对所有 $\beta\in P_X$，
$$
        \int_X\alpha\beta=\int_{\widetilde X} b^*\alpha\,b^*\beta=0.
$$
按硬 Lefschetz 的本原分解，$P_X$ 排除 $hH^{2n-2}(X)$ 后的配对非退化，故 $\alpha=0$。这一证明同时给出每份 $b^*\beta$ 来自 $H_c^{2n}(\widetilde X_U)$，由 $f^{-1}(S\setminus U)$ 上的限制为零即可。

## 3　一份开部就能精确取回整个空间

取 $U$ 不交某个固定的参数超平面，且在光滑纤维开部内。则
$$
       W_{2n}H^{2n}(\widetilde X_U,\mathbb Q)
                 = b^*P_X\oplus\mathbb Q\, b^*h^n .                \tag{3}
$$
左侧正是任意光滑射影紧化的像，可用 $\widetilde X$。设 $E$ 为吹起例外除子，$E=\Gamma\times S$，写 $j:E\to\widetilde X$。在开部上 $f^*\eta=0$，所以 $[E]=d b^*h$。对任何 $\gamma\in H^{2n-2}(X)$，
$$
        d\, b^*(h\gamma)|_{\widetilde X_U}
                       =j_*(\gamma|_\Gamma\boxtimes1)|_{\widetilde X_U}.
$$
$\Gamma$ 连通时其顶次为一维，右侧是 $b^*h^n$ 的倍数。吹起公式的其它项也来自 $j_*H^{2n-2}(E)$，其中含 $\eta$ 的项在开部消失，其余同上。$\Gamma$ 在 $n\ge2$ 时由弱 Lefschetz 连通。最后 $b^*h^n$ 在光滑纤维上有正次数，所有本原输入限制为零，故按 (2) 为直和。

当 $n=1$ 时 $\Gamma$ 是多个点，不能用连通性。这时要删去 (3) 的写法，除非再控制各基点之差在开部的类。后文的精确空间结果只取 $n\ge2$。(1) 和 (2) 对 $n=1$ 仍成立。
