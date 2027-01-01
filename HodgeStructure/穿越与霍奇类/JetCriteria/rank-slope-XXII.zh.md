# 同一张除子，预定局部静止阶越高，换底前的横向厚度必线性增长

沿 [XX](./rank-slope-XX.zh.md) 的 $W=X\times\mathbf P^1,D,\mathcal T,f$。固定 $m,a,p$ 及输入表 $\{e_j\}$，其中 $j_0\le j<m$，至少一项非零。允许 $B$ 变化。考虑在 $\mathcal T$ 上有限多份完美相干层 $J_i$ 及自同态 $M_i$，要求
$$
          M_i^a=0,\qquad
         \mathcal I_D^{\,c} J_i=0,\qquad
               \operatorname{supp}J_i\subset Z\times\{0\}.
$$
理想 $\mathcal I_D$ 总由 $W$ 拉回。给每项取图层，沿 $f$ **导出**拉回到 $W_m$，再用 W1331 的 $K_0$ 读数。允许取有限整组合，要求所给第 $p+1$ 普通读数恰为 XX 式 (1)。记所有这种表中所需的最小共同 $c$ 为 $c(B)$。

**工作手证。** 记 $j_*$ 为最大的非零位置。则
$$
                      a j_*\,B\le c(B)\le c(1)B<\infty .             \tag{1}
$$
所以横向厚度恰按 $B$ 的一次增长。这里先固定 XX 的扭曲底和换底规则，费用按换底前生成层计算。若换底后再任选一份图层代表，XX 式 (6) 已显示只用一阶除子就够，两种费用不可互换。

## 一　为什么每个非零位置都要花这笔代价

在 $\mathcal T$ 上取每份 $J_i,M_i$ 的普通绝对复底插入迹
$$
                 C\in H^{p+1}(\mathcal T,\Omega^{p+1}_{\mathcal T/\mathbb C}).
$$

经等变消解的逐项迹计算，它沿 $f$ 拉回、投到普通沿 $W$ 形式后给出的正是所需图层读数。这一步只用消解各项是丛，不需要 $Lf^*J_i$ 本身为层。[XXI 第一节](./rank-slope-XXI.zh.md) 的因子分解表明
$$
                  C\longmapsto0\quad\text{于 }
          H^{p+1}(\mathcal T,\Omega^{p+1}_{\mathcal T/\mathbb C}(cD)).
$$
也可直接把插入算子乘以 $\mathcal O_\mathcal T\to\mathcal O_\mathcal T(cD)$ 的规范截面。所得箭头为零，故其迹为零。

把这两份微分层沿有限映射 $\mathcal T\to W$ 推前，然后看拉回到 $W_m$ 并取 $[t^j]$ 的 $\mathcal O_W$ 线性层映射。局部以 $s=\lambda^{aB} t$ 表示，任何普通形式都由两种类型组成
$$
                         s^i\alpha,\qquad s^{i-1}ds\wedge\beta,
$$
其中 $\alpha,\beta$ 来自 $W$。沿 $W$ 投影并取 $j$ 次只能有 $i=j$，分别给
$$
              \lambda^{aBj}\alpha,\qquad
                    aB\,\lambda^{aBj-1}d\lambda\wedge\beta.
$$
因而若 $c\le aBj-1$，映射自然延到允许 $cD$ 极点后的整份层。局部直接乘 $\lambda^{-c}$ 即可，延拓在不遇 $D$ 的开部已唯一，故全局粘合。经此因子分解，各输入的第 $j$ 次读数都为零。若该项非零，必有 $c\ge aBj$，得左界。第二种形式不可漏去，否则会无据地再加一。

## 二　从一次构造同时得到全部增长上界

由 XX 第二节的生成层，$c(1)<\infty$。取一次的任一最小表，沿
$$
              W\to W,\qquad (x,\lambda)\mapsto(x,\mu=\lambda^B)
$$
作平坦拉回。一次的扭曲线丛 $\mathcal O(-a D)$ 恰拉为 $\mathcal O(-a B D)$，给出 $\mathcal T_B$；两份 $f$ 与此换底交换。所有生成层仍完美，图算子仍满足 $a$ 次零，原先 $\mu^{c(1)}$ 的消去变为 $\lambda^{Bc(1)}$ 的消去。整个表的读数为原来的 $B$ 倍，因为沿射影直线的点类被拉回为 $B h$。以 $B^{-1}$ 缩放每枚插入算子，不影响幂关系、支撑与消去阶，即得右界。

相同论证允许把共同消去要求放宽为仅 $\mathcal I_D^c M_i=0$ 而不规定整个 $J_i$ 的消去阶，此时最小值也满足同形的两侧比较。该公式不声称对其它改变底环或任意非同型的局部静止机制仍为必要条件。
