# 商格秩三的费马参数，用实际环面曲线给出几何余级一

工作手证。与 normal 189–190 的记号一致。设 $N\ge4$，$F_N(d)\subset\mathbf P^{N-1}$ 为光滑费马超曲面，$d\ge2$。置 $A_d=\frac1d\mathbb Z/\mathbb Z$。取
$$
       a:\mathbb Z^N\twoheadrightarrow M\simeq\mathbb Z^3,\qquad
       h:M\to\mathbb Z,\qquad h(a_i)=1,\quad a_i=a(e_i).
$$
在 $(\mathbb R/\mathbb Z)^N$ 上取一份水平集 $a(x)=\beta\in M_{\mathbb R}/M$，其中 $h(\beta)=0$ 模一。假设
$$
             \sum_i\{x_i\}\ \ge 2
            \quad\text{只要 }a(x)=\pm\beta,\quad x_i\ne0\ \forall i. \tag{1}
$$

**定理。** 对其中任意全非零 $x\in A_d^N$，对应的费马中次本原角色线属于几何余级至少一的有理子空间的复化。这里 $x$ 的和为零模一。证明直接给出限制为零的 Zariski 稠密开部。$\beta$ 不必为零。

## 一　把商格实现为一族二维代数环面

按 $a_N$ 分裂高度，取 $M=\mathbb Z^2\oplus\mathbb Z$，写 $a_i=(v_i,1)$，其中 $v_N=0$ 且各 $v_i$ 生成整 $\mathbb Z^2$。置 $P=\operatorname{conv}(v_i)$，它是二维格多边形。

在射影空间稠密环面末坐标为一的图内，用 $z=(z_1,z_2)$ 构造子环面 $z\mapsto(z^{v_i})_{i<N}$。因整生成性，这是分裂子环面。选取互补环面 $T$，维数 $N-3$，坐标函数为一组单项式 $b_i$，约定 $b_N=1$。于是原环面的点唯一写成 $(b_i z^{v_i})_{i<N}$，费马方程化为
$$
                 f_b(z)=\sum_i b_i^d z^{d v_i}=0 .
$$
取 $P$ 的正规扇的光滑射影细分，得光滑射影环面曲面 $W$，$P$ 给出无基点 Cartier 除子 $L$。全体 $z^{v_i}$ 已包含每个顶点的截面，所以本身没有共同零点。因而
$(b,z)\mapsto [b_i z^{v_i}]$ 在 $T\times W$ 上是态射。

一般 $b$ 时方程给出 $W$ 上的光滑连通曲线 $C_b$，且稠密地遇到二维环面。确实先把所有系数任取为非零常数。这个线性系无基点、像维数为二，Bertini 给出光滑既约一般成员。取出末项系数作常数归一化，再将其它系数开 $d$ 次根，并用上述环面的唯一分解，便得到这里的 $f_b$ 和一次 $z$ 平移。平移保留该性质。缩至非空光滑仿射开部 $T^\circ\subset T$，得到光滑真曲线族
$$
             \pi:\mathscr C\to T^\circ,\qquad j:\mathscr C\to F_N(d) .
$$
在二维环面内部，$j$ 是到费马簇某稠密开部的同构。

## 二　角色在曲线一次上同调上消失

子群 $K=(\mu_d)^2$ 平移 $z$ 而固定底，经 $z^{v_i}$ 成为费马坐标旋转的子群。选取 $x_i=k_i/d\bmod1$。其在 $K$ 上的角色指数为
$$
            \lambda=\sum_i k_i v_i\bmod d\mathbb Z^2,
                      \qquad \lambda/d=\pm\beta
$$
右侧已按前述分裂去掉高度坐标。可能的对偶号无关。

因 $W$ 是光滑完备有理曲面，$H^1(K_W)=0$。由伴随留数正合列，$C_b$ 的正则微分都来自 $K_W+C_b$ 的截面。具体在环面上只需
$$
             \frac{z^m}{f_b(z)}
                         \frac{dz_1}{z_1}\wedge\frac{dz_2}{z_2},
                           \qquad m\in\operatorname{int}(dP)\cap\mathbb Z^2 .
$$
这里在每个边界除子取阶即知，分母所定的 $dL$ 要求对 $dP$ 满足非严格式，两份对数微分的体积在每枚边界上恰有一阶极点，故变为严格不等式。可比较 [Castryck–Cools，Theorem 2](https://arxiv.org/pdf/1106.3762#page=9)。分母和对数体积在 $K$ 下均不变，所以只取分子角色。

若这样的 $m$ 满足 $m\equiv\pm\lambda\bmod d$，则 $m/d$ 是各 $v_i$ 的严格正凸组合 $\sum_i a_i'v_i$。可先给每个编号位置同一份小正系数，再用剩余内点表示；重复坐标也能做到。于是 $0<a_i'<1$，且 $\sum a_i'=1$，$a((a_i')_i)=\pm\beta$ 模格，违背 (1)。所以两个角色都不在 $H^{1,0}(C_b)$ 中，由共轭亦不在 $H^{0,1}$ 中。

## 三　从相对消失取得实际支撑

令 $m_0=N-2$，取原角色线上的 $\alpha$，在 $\mathscr C$ 上看 $j^*\alpha$ 的普通上同调。因 $\pi$ 的一次直像没有所求角色，且光滑仿射底维数 $m_0-1$，Leray 在总次数 $m_0$ 的该角色中只有
$$
                       H^{m_0-2}(T^\circ,R^2\pi_*\mathbb C)
$$
可能不为零。零次直像项由仿射消失，二次直像为常值且 $K$ 作用平凡。特别在该角色上，沿纤维积分 $\pi_*$ 为单射。也可用边缘映射理解，滤过其余各档已全为零，且二次直像项无更高直像给出的入箭头。

若 $\lambda\ne0$，则 $j^*\alpha=0$。若 $\lambda=0$，取 $j^*$ 拉回超平面类并除以其沿每个纤维的正次数，得 $K$ 不变的 $\ell$，满足 $\pi_*\ell=1$。由投影公式和上述单射，
$$
                    j^*\alpha=\ell\,\pi^*\pi_* j^*\alpha .
$$
回到所有原坐标非零的开部，超平面丛已平凡，故右边为零。于是两种情形都在原费马簇上一份实际稠密开部得到消失，定理成立。
