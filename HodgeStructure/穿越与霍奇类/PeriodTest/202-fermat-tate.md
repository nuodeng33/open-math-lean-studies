# 六字的整分布障碍只需二素数层，第一步是在整格取一次边界

工作手证。以下的目标是得到短字可能涉及的**整**障碍清单。不把有理向量空间内的消失当作代数性。沿 [180](./180-fermat-bound.md)、[181](./181-fermat-geometric.md) 及平行稿 rank-slope-XLIV，设
$$
 \mathcal U(d)=\mathbb Z[A_d]\Big/
        \langle [a]-\sum_{\ell b=a}[b]:
                   \ \ell\mid d\text{ 素数},\quad a\in A_{d/\ell}\rangle,\qquad
             \sigma[a]=[-a].
$$
此处**包括零字母**，$A_d=\tfrac1d\mathbb Z/\mathbb Z$。写
$$
          T^\epsilon(M)=
           \frac{\ker(1-\epsilon\sigma:M\to M)}{(1+\epsilon\sigma)M},
             \qquad\epsilon=\pm1.
$$
即偶、奇两份 Tate 群，均为 $\mathbb F_2$ 空间。

## 一　整格与标准关系

按 [Kubert 定理 4.14](https://www.numdam.org/article/BSMF_1979__107__179_0.pdf#page=22)，有限层在普遍普通分布中的像自由，秩 $\varphi(d)$。以下核对有限表示并选一组相容基。对每个素幂 $r^j\mid d$ 的精确阶标签，以乘 $r$ 归入其父标签。每个父标签下禁用一枚子标签。第一级的子标签仅指非零 $r$ 阶枚，无零标签。每个素数处可取零标签或任一级未禁用的标签。其组合即整基。

确实，在第 $j$ 级有某个禁用标签的字，可由分布改写为同父其余子项的负和及父层项。若把其它素数分量总和记作 $b$，该父层项是 $[rb+\text{父}]$，并在 $j=1$ 时再减去 $[b]$。其它素数分量可能被同步缩放，但其各自的阶不变。按各级数之和、禁用标签数作字典序归纳，故上述字张成。

在 $r^e\parallel d$ 处的选择数为
$$
         1+(r-2)+\sum_{j=2}^e(\varphi(r^j)-\varphi(r^{j-1}))
                                                         =\varphi(r^e).
$$
全部生成元个数正好等于上述自由像的秩，故这些确为整基，亦证明了内部关系的充分性。各层取同一批禁用子标签时，小层基就是大层基的一部分。

称各素数处的级数 $\mathbf j=(j_r)$ 为一份指标。按分量偏序过滤，取一份指标处的商，把严格更小的各层除去，得到
$$
                         V_{\mathbf j}=\bigotimes_{j_r>0} V_{r,j_r}.
$$
$V_{r,j}$ 为精确阶 $r^j$ 的各标签自由整模除以每份同父子标签的总和。上述基的归纳证明同时核实这个等式，各父独立，单亲族大小为 $r-1$ 或 $r$。相应地 $\sigma$ 为同时取负。将系数扩到复数，每个 $V_{r,j}$ 留下的乘法角色恰为导子 $r^j$ 的那些。因而 $\mathcal U(d)_{\mathbb C}$ 是 $(\mathbb Z/d)^\times$ 的正则表示。

若 $x=(x_i)$ 是平衡字，$w=\sum_i[x_i]$ 在 $\mathcal U(d)$ 内是**整不变量**。确实 $[a]\mapsto\{a\}-1/2$（$a\ne0$，零字母送零）及其所有单位平移均通过分布关系。在每个奇角色上这批函数并非全零，可在该角色的实际导子层用一枚本原字母检验，由[本原奇特征的第一广义 Bernoulli 数非零](https://pazuki.perso.math.cnrs.fr/index_fichiers/RMSLNS-Vol-26.pdf#page=16)即得。因此按每个角色重数一及平衡性，$w$ 的全部奇分量为零。由整格无挠得 $w=\sigma w$。

在 $T^+(\mathcal U(d))$ 中，零字母独立给一份 $\mathbb F_2$。在 $\mathcal U(d)/(1+\sigma)$ 中除这枚零字母外，正是 180 的整群模 $S(d)$，因为零处的奇素数分布已由相反对消去，二分布只额外给 $[1/2]=0$。所以平衡字之差在 $T^+$ 内相等，恰好表示其差为标准整关系。有符号字也一样。关于包含的自然性，下文使用 [Kubert 命题 3.2、3.3](https://www.numdam.org/article/BSMF_1979__107__203_0.pdf#page=11)。对任意整除层，$T^\epsilon$ 含入后为单射。素数名单相同且均含四或均为奇数时为同构。若仅含二不含四，则 $\mathcal U(2d')=\mathcal U(d')$ 对奇 $d'$ 由上述整基直接可知。任意整除层的单射具体先在两端用这条识别去掉单二，然后用命题 3.3 将已有的素数升至其在大层的完整幂，此步为同构；再由命题 3.2 添入余下互素的因子。故两种符号下真正的信息名单都是
$$
    \mathcal P(d)=\{p:p\text{ 为奇素数且 }p\mid d\}
                      \cup \{4:4\mid d\}.
$$

## 二　保留其它素数的扭曲作用

设 $d=P n$，$P=p^e>2$ 是完整素数幂，$p\nmid n$。用 $u$ 表 $P$ 阶标签，$b\in A_n$。令 $E$ 是 $[u,b]$ 的自由整群，模去
$$
             [u,b]=\sum_{\ell c=b}[\ell^{-1}u,c],
        \qquad \ell\mid n\text{ 素数},\qquad b\in A_{n/\ell}.
$$
$\ell^{-1}u$ 指 $P$ 主分量内除以 $\ell$。注意这里的扭曲不可去掉。定义
$$
  J:\mathcal U(n)\to E,\ [b]\mapsto\sum_u[u,b],\qquad
  \pi:E\to\mathcal U(n),\ [u,b]\mapsto[b].
$$
两者均合法，因为单位重排 $u$，且 $\pi J=\varphi(P)$。置 $Q=\mathcal U(d)/\mathcal U(n)$。

有等变短正合列
$$
           0\longrightarrow\mathcal U(n)\xrightarrow{J}
                        E\xrightarrow{[u,b]\mapsto[u+b]}Q\to0 .      \tag{1}
$$
满射因为非零的低阶 $p$ 部分可逐次展开到满阶。$J$ 的像映为零，因为
$$
           \sum_u[u+b]=[p^e b]-[p^{e-1}b]\quad\text{于 }\mathcal U(d).
$$
故 $\operatorname{rk}E\ge\varphi(n)+\operatorname{rk}Q=\varphi(d)$。而在 $n$ 的各级按第一节消去禁用子标签，$u$ 仍只在满阶标签间置换，所以恰有 $\varphi(P)\varphi(n)$ 个生成元。所得是整基。$J$ 把第一节每个基元送到相应的全体 $u$ 之和，商无挠。秩比较得 (1)。

$T^\pm(E)=0$。按 $n$ 的指标总级数过滤，分次项是 $P$ 阶标签的自由整群张 $V_{\mathbf j}$，因为扭曲只发生在严格降级的项。对 $P>2$，$\sigma$ 在这份满阶标签上没有不动点，所以每一对标签与剩余张量所给的模均为交换两份的自由模，第二份用 $\sigma$ 识别即可，两份 Tate 群都为零。由有限过滤得断言。

由 (1) 的连接和 $0\to\mathcal U(n)\to\mathcal U(d)\to Q\to0$ 及 Kubert 的单射，于是有
$$
  0\to T^\epsilon(\mathcal U(n))\to T^\epsilon(\mathcal U(d))
         \xrightarrow{\partial_p} T^{-\epsilon}(\mathcal U(n))\to0. \tag{2}
$$
这里连接用 $1-\epsilon\sigma$。对固定的 $P$，在 $n$ 的整除层上这些箭头完全自然。若原元素已来自不含 $p$ 的层，则送零。

## 三　对短字的一次整边界取小的有理代表

取平衡字的 $w=\sum_i[x_i]$，写 $x_i=a_i+b_i$，其中 $a_i$ 的阶为 $p^{s_i}$，$b_i\in A_n$。选定 $E$ 中的整提升
$$
       v=\sum_{s_i>0}\ \sum_{p^{e-s_i} u=a_i}
                        [u,p^{-(e-s_i)}b_i].
$$
这确为 $w\bmod\mathcal U(n)$ 的原像，来自低阶升到满阶的分布展开，允许 $s_i=e$。于是
$$
                   (1-\sigma)v=J z_p,\qquad z_p\in\mathcal U(n),
$$
$z_p$ 是**整反不变量**，其 $T^-$ 类正是 (2) 的 $\partial_p[w]$。用 $\pi$ 后可在有理系数群中精确写成
$$
      z_p=\sum_{s_i>0}\frac{[b_i']-[-b_i']}{\varphi(p^{s_i})},
                    \qquad b_i'=p^{-(e-s_i)}b_i .                  \tag{3}
$$
因此在保留系数重数的有理字母表中绝对值和至多 $2N/(p-1)$。后面只对原整字取一次 (3)，**不把短的有理表达式接着当成下一级的整提升**。多重素因子会在这种错误做法中丢掉二挠余项。
