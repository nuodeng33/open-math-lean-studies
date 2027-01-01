# 椭圆辅助曲线（三）一处好约化就能选择有理数上的辅助曲线

**工作手证，待复核。** 沿 [I](./elliptic-I.zh.md)，$X$ 为任意光滑射影复簇。取 $L\subset\mathbb C$ 及 $X_L$，$L/\mathbb Q$ 有限生成。若存在离散赋值 $v$ 延长一枚有理素数 $q$ 的赋值，且 $X_L$ 在此有光滑适当模型，就可取
$$
        E/\mathbb Q,\qquad j(E)=1/q .
$$
则**全部余维同时**
$$
                         W_E=A^p(X),\qquad C_E=A^p(X)_\mathbb C .    \tag{1}
$$
例如取 $c=1/(1728q-1)$，$E:y^2=x^3+3cx+2c$。这是另一条选择，不要求大次数，也不要求 $X$ 的霍奇数预先有界。

适用的 $q$ 包含除有限例外外的全部素数。确实把一份固定的 $X_L$ 铺开在有限型整 $\mathbb Z$ 概形上，缩小至底正则、族光滑射影。可先在有理数底上取光滑开部，再铺开并倒掉有限多个素数，令底至剩余整数基光滑。像含非空开部。在每个非空闭纤维上取一个分量的泛点，即得所需的离散赋值。该处 $q$ 可作一致化参数。

## 一　惯性在哪边非平凡

给定任一条 $C$ 和 I 的实际对应，把数据同时定义在某个有限生成 $K/L$ 上。原赋值延到 $K$ 的离散赋值可先在有限超越基上用 Gauss 赋值，再在剩余有限扩张上任意延长。所需的良好模型在换底后仍光滑适当。记 $\widehat K$ 为所得完备域。取 $\ell\ne q$，把完备域的惯性作用经限制送到 $K$ 的绝对伽罗瓦作用中。

* 在 $X$ 的全部 $\ell$ 进上同调上它平凡，由[光滑适当换底及专门化](https://stacks.math.columbia.edu/download/etale-cohomology.pdf#page=195)。Tate 扭转也平凡，因为所有 $\ell$ 幂次单位根都在非分歧扩张中。
* 在 $E$ 的一次上同调上，取有限扩张后它有无限幺幂像。因 $j=1/q$ 的负赋值，在 $\mathbb Q_q$ 的一份有限扩张上 $E$ 有 [Tate 一致化](https://warwick.ac.uk/fac/sci/maths/people/staff/david_loeffler/research/rigidgeom/kedlaya.pdf#page=7)，记参数为 $c_0$，$v(c_0)>0$。将这份有限扩张合到 $\widehat K$。这里只需在有限的 $q$ 进数域使用一致化，既有的挠点及其伽罗瓦作用可直接向更大完备域取限制。

具体地，在 [Tate 挠点的两份坐标](https://www.ms.u-tokyo.ac.jp/~mieda/pdf/p-adic-uniformization.pdf#page=4) 中，惯性固定 $\ell^a$ 次单位根，对另一份 $c_0^{1/\ell^a}$ 只会乘一枚单位根。此作用不能全为有限像，否则再过有限扩张可使惯性固定所有这些根。非分歧扩张不改变值群，但 $v(c_0)/\ell^a$ 不可能始终在一个离散值群内。这也说明余域不必有限。对一次上同调取对偶仍有无限幺幂像，取任何有限指数子群仍如此。

## 二　在曲线的一侧取正规核

记 $V=H^1(E)$、$P=H^1(C)$，取源上的 Mumford–Tate 群
$$
                       M=\operatorname{MT}(E\times\operatorname{Jac} C).
$$
$E$ 无复乘，因 $j$ 非整。按 I，$M$ 的导出李代数有一份有理单理想 $\mathfrak s$ 同构地投到 $\mathfrak{sl}(V)$。确实这里所有一次上同调权相同，加入权标量只会改变中心。

令 $\Phi:V\otimes P(1)\to H$ 为给定的实际对应。其核是有理霍奇子结构，故受 $M$ 保持。在商
$$
                 B=(V\otimes P(1))/\ker\Phi
$$
上取 $M$ 作用的正规核 $N$。扭转中的 Tate 因子可用 $\bigwedge^2 V$ 的对偶表示。此处 $B$ 上的 $M$ 作用只需由**源的商**定义，完全无需给任意 $X$ 假设一个相容的代数单值猜想。

阿贝尔簇在有限生成特征零域上的已知包含
$$
         G_\ell(E\times\operatorname{Jac} C)^\circ
                                  \subseteq M_{\mathbb Q_\ell}
$$
见 [Lombardo 定理 2.12](https://aif.centre-mersenne.org/item/10.5802/aif.3035.pdf#page=10)，这里只用该定理的一向包含。经贝蒂与 étale 比较，$\ker\Phi$ 的扩标量就是该实际对应的 $\ell$ 进核。因而惯性作用在 $B\otimes\mathbb Q_\ell$ 上平凡。取惯性的有限指数子群，令其在源上落在所示的连通分支内，则它落在 $N(\mathbb Q_\ell)$ 中。

$N$ 在 $V$ 上的像因此含有一维幺幂群。确实第一节中的无限上三角幺幂像在相应的一维群内 Zariski 稠密。于是 $\operatorname{Lie} N$ 的导出方向向 $\mathfrak{sl}(V)$ 有非零像。因它是 $\operatorname{Lie}M$ 的理想，且在导出李代数中只有 $\mathfrak s$ 能有这种像，得
$$
                         \mathfrak s\subseteq\operatorname{Lie}N .
$$
这里可先在 $\mathbb Q_\ell$ 上与 $\mathfrak s$ 取括号得到整份 $\mathfrak s_{\mathbb Q_\ell}$，再由有理子空间扩标量的忠实性回到 $\mathbb Q$。

## 三　真正取回代数循环

按 I 的分解，$P$ 相对 $\mathfrak s$ 只含标准表示 $V$ 和平凡表示，全部标准部分正是若干份霍奇结构 $V$。商 $B$ 在 $\mathfrak s$ 上平凡，故仅能由各 $V\otimes V(1)$ 中的 $\bigwedge^2 V(1)$ 张满。具体选好 $V\to P$ 的一组有理霍奇箭头。它们都由 $E\times C$ 上的有理除子给出。用 $E\times E$ 对角的一次项，沿第二槽施这些箭头，再与原 $Z$ 相交并积掉两条曲线，就得到一批实际余维 $p$ 代数循环，其类张满 $\operatorname{im}\Phi$。由 I 的反向包含即得 (1)。

更强地，原 $Z$ 在两个曲线槽都取一次后的整个有理上同调类，是 $X$ 上代数类与 $E\times C$ 上除子类的外积之和。的确其对应的 $\Phi$ 已落在平凡霍奇空间 $A$ 内，抽取 $A$ 的一组有理基后，每个系数是 $E\times C$ 上的有理 $(1,1)$ 类。这是上同调分解，不是原 Chow 群中的循环等式。
