# 563　固定整曲线参数空间上同时取到所有临界估计

用[第 561 页](./561-carrier-table.zh.md)的整链与投影。沿同组 moving-curve-VI、VII 取 $L$ 很丰沛，$r=2n$，$Q$ 为 Grassmannian 上的秩 $r$ 万有商，$U_{\rm par}$ 为每一点都表示 $X$ 上一条整代数曲线的开部。只须在起初把固定次数 $b$ 加大到 $\dim F_b\ge 2r h$，其中 $h$ 为该组第七份的固定颜色数，与整链无关。以下执笔的临界幂次取自该组提出的曲率问题。

**工作手证。** 给每个充分大整数 $k$，有光滑嵌入 $\phi_k:X\to U_{\rm par}$，满足
$$
           \operatorname{ch}(\phi_k^*Q)=e^{kL}(r+a\alpha),\qquad
                \|d\phi_k\|_\infty\le C\sqrt k .
$$
$\alpha$ 为霍奇类时全部上同调拉回保型。取商联络的无迹曲率 $F_k^\circ$，记 $\zeta_{p,k}$ 为该丛第 561 页所列的正规化形式。则对 $1\le b'\le\infty$ 同时有
$$
       \|F_k^\circ\|_{L^{b'}}\le C k^{1-p/b'},\qquad
       \|\bar\partial\phi_k\|_{L^{b'}}
                           \le C k^{1/2-p/b'},                           \tag{1}
$$
且对任意光滑 $(d-2p)$ 形式 $\psi$，
$$
          \left|\int_X \zeta_{p,k}\wedge\psi-a\int_C\psi\right|
                   \le C_0 k^{-1/2}\|d\psi\|_\infty .                   \tag{2}
$$
离开 $S$ 后这两份范数在紧集上以任意固定 $k$ 的负幂趋零。特别临界 $L^p$ 曲率有界，$(0,2)$ 曲率在 $L^1$ 趋零。

## 一　峰值列与第二尺度

写 $\delta=k^{-1/2}$，暂取 $B\delta\le\epsilon\le\epsilon_0$，$B$ 为可依赖初始链的固定大常数。令 $\Pi=\Pi_\epsilon$。照 moving-curve-VII 取 $\delta$ 分离极大点集，分 $h$ 色，每组 $\mathcal S_a$ 内距离至少 $D\delta$，$D$ 由峰值高斯尾预先固定。用相同的全纯峰值 $s_{y,k}$，取
$$
        A_a(x)=\sum_{y\in\mathcal S_a}s_{y,k}(x)\Pi_x\Pi_y,\qquad
                  u_a=\sum_{y\in\mathcal S_a}s_{y,k}.
$$
将全部色块并成一份商 $A$，余列补零。因 $\|\nabla\Pi\|_\infty\le C/\epsilon$，
$$
                 A_a=u_a\Pi_x+O(\delta/\epsilon).
$$
$\sum |u_a|^2$ 在两正常数之间。故选 $B$ 充分大后是到 $V_\epsilon\otimes L^k$ 的一致满射，识别与逆均一致有界。该选择在确定 $h$ 与 $U_{\rm par}$ 后进行。

记靶端背景为 $D_k=\nabla^{V_\epsilon}\otimes1+1\otimes\nabla^{L^k}$，前者正是投影联络。记 $s(x)=\operatorname{dist}(x,S)$，对任一预定的大常数 $J$ 置
$$
                w(x)=(1+s(x)/\epsilon)^{-J}.
$$
所有在 $\Pi$ 的导数上取得的界可另乘 $w(x)$，调整常数即可。峰值和中的 $\Pi_y-\Pi_x$ 给出 $O(d(x,y)/\epsilon)$，按高斯加权求和后仍可另取 $w(x)$。确实离开 $S$ 的足够大 $O(\epsilon)$ 管时，该差非零要求 $d(x,y)\ge s(x)/2$，故有任意次衰减。

故商映射全导数为 $O(1/\delta)$，反全纯导数由
$$
              \sum_y s_{y,k}\,\Pi_x(\bar\partial\Pi_x)(\Pi_y-\Pi_x)
$$
逐色控制，至多 $C\delta\epsilon^{-2}w(x)$。这里先在靶联络下求导再限于核，故已计入商空间的投影。

## 二　商联络相对投影联络

通过 $A$ 给出的商识别，把商联络写为 $D_k+B_k$。按 moving-curve-VIII 的两点相消，用当前尺度得到
$$
 \begin{array}{ll}
    AA^\dagger=\rho\,1+R,\quad &(D_kA)A^\dagger=\lambda\,1+S_0,\\
    |R|\le C\delta^2\epsilon^{-2}w, &
                  |\nabla R|\le C\delta\epsilon^{-2}w,\\
    |S_0|\le C\delta\epsilon^{-2}w, &
                   |\nabla S_0|\le C\epsilon^{-2}w .
 \end{array}
$$
其中 $\rho=\sum_a|u_a|^2$，$\lambda=\sum_a(\nabla u_a)\bar u_a$。逐项看，同色 $y,z$ 记 $t=d(x,y)+d(x,z)$。$\Pi_x\Pi_y\Pi_z\Pi_x-\Pi_x$ 经展开为 $O(t^2/\epsilon^2)$，一阶为 $O(t/\epsilon^2)$，由 $\Pi_x(\Pi_y-\Pi_x)\Pi_x=-\Pi_x(\Pi_y-\Pi_x)^2\Pi_x$。$\Pi_x(d\Pi_x)\Pi_y\Pi_z\Pi_x$ 为 $O(t/\epsilon^2)$，一阶 $O(1/\epsilon^2)$。峰值 $i$ 阶导带来 $\delta^{-i}$，乘 $t^j$ 后求和省 $\delta^j$。故上述估计只用两阶导数，权 $w$ 按第一节保留。

利用 $B_k=-(D_kA)A^\dagger(AA^\dagger)^{-1}$，在标量项外得
$$
           |B_k^\circ|\le C\delta\epsilon^{-2}w,\qquad
            |\nabla B_k^\circ|\le C\epsilon^{-2}w .
$$
确实 $(AA^\dagger)^{-1}-\rho^{-1}1$ 的阶与 $R$ 相同，一阶至多 $C\delta\epsilon^{-2}w$，再用 $|\lambda|\le C/\delta,\ |\nabla\lambda|\le C/\delta^2$。去掉标量后，$D_k+tB_k$ 在 $0\le t\le1$ 上的无迹曲率始终 $O(\epsilon^{-2}w)$，因初始投影曲率已是该阶。用高斯估计后附上的权满足 $\int w\le C\epsilon^{2p}$，按第 562 页的覆盖界对二进环带求和即可。于是
$$
            \|F_k^\circ\|_{L^{b'}}\le C\epsilon^{2p/b'-2},\qquad
            \|\bar\partial\phi_k\|_{L^{b'}}
                          \le C\delta\epsilon^{2p/b'-2}.                 \tag{3}
$$

## 三　保持指定的整链

沿 $D_k+t B_k$ 的 Chern–Weil 传递公式，$\zeta_{p,k}-\zeta_p(\Pi_\epsilon)$ 为一份 $L^1$ 范数至多 $C\delta$ 的形式的外微分。因为标准不变多项式只含无迹部，传递式用一份 $B_k^\circ$ 与 $p-1$ 份当前无迹曲率，故积分至多 $C\delta\epsilon^{-2p}\int w$。张线丛对初值的无迹曲率没有影响。于是第 561 页 (1) 的误差变成至多 $C(\epsilon+\delta)$。

按 moving-curve-VII 第三节用任意小一般扰动使商映射为进入 $U_{\rm par}$ 的光滑嵌入。可保留全部估计。例如在满射本身上作任意小 $C^2$ 扰动，因核映射是下沉，仍可施一阶及双点横截。按每个 $k$ 另选小量，使额外的范数误差小于 $e^{-k}$，再沿该小量的直线同伦用同一传递式，保留 (2) 的 $d\psi$ 界。最后取 $\epsilon=B\delta$ 即得 (1)、(2)。
