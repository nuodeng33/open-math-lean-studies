# 单独备忘，Foulkes–Howe 典范映射的二次界能否缩短

此页与霍奇猜想进度分开。不主张首创，未做 Lean 回放。出发点是 [OpenAI，Quadratic stabilization of the canonical Foulkes–Howe map，2026-09-25](https://github.com/openai/math/tree/main/preprints/Quadratic-Stabilization-of-the-Canonical-Foulkes-Howe-Map-September-25-2026)，可核对[原 TeX 的末段归纳](https://github.com/openai/math/blob/main/preprints/Quadratic-Stabilization-of-the-Canonical-Foulkes-Howe-Map-September-25-2026/build/paper.tex#L283-L399)及[原有形式化工作说明](https://github.com/openai/math/blob/main/lean/docs/210.md)。所用对角判据与二元分解来自原文。这里只改最后一批求导的单射条件，并控制归纳所需的小参数。

**手证。** 有限维复向量空间 $V$ 上的典范极化映射
$$
 \operatorname{Sym}^b(\operatorname{Sym}^a V)
                  \longrightarrow\operatorname{Sym}^a(\operatorname{Sym}^b V)
$$
在 $a\ge2,b\ge(a-1)^2$ 时满射。原文充分界是 $a(a-1)$，这里只减少线性项。

## 一　整批求导的条件

对变量 $x,y$ 的双齐次式，$D=y\cdot\partial_x$。若次数为 $(p,q)$，则
$$
                  0\le s\le p-q \quad\Longrightarrow\quad
                 D^s\ \text{在该双齐次空间上单射}.
$$
确实，Pieri 分解中各二行分量无重数。对第 $j$ 个最高向量
$[xy]^j x_1^{p-j} y_1^{q-j}$，其中 $0\le j\le q$，$s$ 次求导只从 $x_1^{p-j}$ 取幂，$p-j\ge s$，所得不为零。等价地可按这两组变量的 $\mathfrak{sl}_2$ 不可约串直接读出。其余变量作任意系数。该条件比逐个要求当前 $x$ 次数大于当前 $y$ 次数宽松，后者需 $2s-1\le p-q$。

## 二　归纳

照原文的对角判据，令 $T$ 为 $\operatorname{Sym}^bV$ 上对称 $a$ 线性型，假设只要 $P$ 是 $b$ 个一次式的乘积就有 $T(P,\ldots,P)=0$。需证 $T=0$。这是因为典范映射像由 $P^{\otimes a}$ 张成，用纯幂极化每个源因子即可。$a=1$ 显然，$(a,b)=(2,1)$ 的映射是恒等，也单独处理。其余令
$$
                     r=a-1,\qquad m=b-r .
$$
所取范围保证 $m\ge1$。若 $r\ge3$，$m\ge r(r-1)\ge(r-1)^2$。若 $r=2$，则 $m\ge2$。所以 $(r,m)$ 总在归纳范围内。

令 $Q=y_1\cdots y_m$。$(x^r+c t^r)Q$ 对每个复数 $c$ 都完全分解。取 $c$ 的一次系数，得
$$
                       T(x^rQ,\ldots,x^rQ,t^rQ)=0 .
$$
从 $T(x^rQ,\ldots,x^rQ,t^b)$ 依次将 $t$ 向每个 $y_i$ 求一次方向导数，只改变最后一槽，结果为上述零式的非零倍。第 $i$ 步的源、目标次数分别为 $b-i+1$ 与 $r$，故每步单射。于是最后一槽换成 $t^b$ 仍为零。固定 $x,t$，对前 $r$ 槽套归纳，得到
$$
                   T(x^r Q_1,\ldots,x^r Q_r,t^b)=0
$$
对任意相互独立的 $Q_i\in\operatorname{Sym}^m V$ 都成立。

从 $T(v_1^b,\ldots,v_r^b,t^b)$ 出发。第 $i$ 批做 $(x\cdot\partial_{v_i})^r$，产生所需的 $x^r$，此前批在 $x$ 上已累积 $(i-1)r$ 次，当前 $v_i$ 仍是 $b$ 次。整批单射只要求
$$
                            b-(i-1)r\ge r .
$$
这由 $b\ge r^2$ 保证。所有批做完落到上式，故原先的 $T(v_1^b,\ldots,v_r^b,t^b)$ 恒零，纯幂张成即得证。

**界的局限。** 若只依靠最后的整批算子对全部多齐次式的单射，其界不能再降。在 $r$ 个独立向量变量 $v_i$ 上取非零的 $r$ 阶行列式的 $b$ 次幂。各自作 $v_i\mapsto v_i+s_i x$，行列式按所有 $s_i$ 的总次数至多一，故其幂在 $b<r^2$ 时没有 $s_1^r\cdots s_r^r$ 项。这并没有反驳更小次数的典范映射满射，因为原先对角条件还包含额外约束。
