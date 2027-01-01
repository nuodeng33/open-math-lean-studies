# 任一允许方向都有整族，使完整负循环可见而任给长的低阶截断全失效

**工作手证，待独审。** 取 [silent-I–III](./silent-I.zh.md) 的 $\eta,T$，$a\ge2$ 任给。第 $a$ 级参数 $T$ 是约化连通射影概形，正规化为两份射影空间，特例只在一枚交点。令
$$
              D(Z)=R\Gamma(Z,\widehat{\mathrm dR}_{Z/\mathbb C}) .
$$
使用导出 Hodge 滤过 $F^j$，记权 $j$ 的复负循环陈特征为
$$
              \operatorname{ch}^-_j\in H^{2j}(F^jD).
$$
这一识别可由 [PTVV 第 1 节](https://arxiv.org/pdf/1111.3209#page=17) 的约定及 [Bals 的有理循环分解](https://arxiv.org/abs/2301.03112) 给出。本文说截断时保留全部导出项，包括余切复形的负次项。

## 一　一个真非零的连接

取
$$
                  \tau=\partial\eta\in H^2(F^1D(T))
$$
为 $F^1D\to D\to R\Gamma(\mathcal O)$ 的连接。按 [Bhatt 推论 4.27](https://arxiv.org/pdf/1207.6193#page=12) 后接 Hartshorne 代数 de Rham 与贝蒂上同调的比较，$H^1D(T)=H^1(T^{\rm an},\mathbb C)=0$。所以 $\eta\ne0$ 使 $\tau\ne0$。另一方面，前三页给出 $\eta$ 在 $D/F^a$ 的提升，于是
$$
                 \tau\mapsto0\quad\text{于 }H^2(F^1D/F^a).
$$

$T$ 固定时，$\tau$ 终被某个有限截断看见。对 $D(T)/F^j$ 各次上同调有限维，因有限份导出外幂为上有界凝聚复形且 $T$ 射影。若 $\eta$ 在每一截断都有提升，各级有解的仿射子空间投到任一固定截断给出递降的非空有限维仿射子空间，故最终稳定。逐次取相容提升，再用完备性与逆极限上同调的标准短正合列，就得 $\eta$ 在 $H^1D(T)$ 的提升，矛盾。下一页另给一枚具体上界。

## 二　将所有允许方向放到整类中

给任意光滑连通复射影簇 $X$，取
$$
   b\in V^p=\operatorname{im}\left[
        H^p(X,\Omega^p_{X/\overline{\mathbb Q}})
                       \to H^p(X,\Omega^p_{X/\mathbb C})\right].
$$
允许 $p=0$。按 Hodge 分解取 $b_{\rm cl}\in H^{2p}(F^pD(X))$ 在普通 $H^{p,p}$ 中的纯型提升，分次 $p$ 给出 $b$。则存在整类 $x\in K_0(X\times T)$，在 $X\times T^{\rm sn}$ 上为整零，并满足
$$
          \operatorname{ch}^-_{p+1}(x)=b_{\rm cl}\boxtimes\tau ,
              \qquad \operatorname{ch}^-_j(x)=0\quad(j\ne p+1).
                                                                    \tag{1}
$$
特别当 $b\ne0$ 时，式 (1) 完整权非零，但
$$
 \operatorname{ch}^-_{p+1}(x)\mapsto0\quad
       \text{于 }H^{2p+2}(F^{p+1}D(X\times T)/F^{p+a}) .             \tag{2}
$$

证明。按主册 W1370 先在 $\mathbb Q$ 底的 Hochschild 上取绝对提升乘 $\eta$，走 $HH_{-1}\to HC_{-1}\to HN_0$。因 $\eta$ 在半正规化为零，按 [Cortiñas–Haesemeyer–Schlichting–Weibel 第 4 节](https://arxiv.org/pdf/math/0502255#page=14) 的相对等价，得到所述的整 $x$。这一步与 W1370 完全相同，包括未先将 $K$ 有理化。

传到 $\mathbb C$ 底的 Hodge 分解。该 Hochschild 输入只在权 $p$，按 HKR 是 $b\boxtimes\eta$，属于
$H^{2p+1}(F^pD/F^{p+1})$。到普通循环再到负循环的复合是
$$
  H^{2p+1}(F^pD/F^{p+1})\longrightarrow H^{2p+1}(D/F^{p+1})
                   \xrightarrow{\partial}H^{2p+2}(F^{p+1}D).
$$
这是带形式次数的混合复形中首项包含和商复形连接的直接写法。以 $b_{\rm cl}$ 的闭代表乘 $\eta$ 的任意提升，求微分只在第二因子产生余项，即 (1)。总符号可对原输入一次约定。若改变 $b_{\rm cl}$ 的高次提升，高次差与 $\tau$ 的乘积进入 $F^{p+1}D$ 后已经为零，因为 $\tau$ 在 $D(T)$ 为零。由于 $\tau$ 来自 $F^aD(T)$，乘法立即给 (2)。

最后选 $X$ 上闭调和 $(\dim X-p,\dim X-p)$ 形式，使与 $b_{\rm cl}$ 配对为一。沿 $X$ 乘它再积分，是把滤过降低 $p$ 的链映射，作用在 (1) 正好给回 $\tau$，因而 (1) 非零。这里仅对 $X$ 用光滑适当的 Dolbeault 比较。积空间的有限截断用仿射图上的相对半自由分辨与 $X$ 向光滑形式作总复形，再沿各图下降，等于形式次数合计截断的外张量。因 $X$ 部分的滤过长度有限，通过逆极限仍保留该积分。由全部这样的泛函还可取回 $b$ 本身。

## 三　能与不能从这份例子推出什么

一个简单特例是 $X$ 为一点，$p=0$，$b=1$。此时已经是 $T$ 上的整 $K_0$ 见证。在一般 $X$ 上，每个绝对允许的 $b$ 均可在同一份 $T$ 上如此处理，且该整类在每个闭纤维为零。任意经普通 Hochschild 或普通微分的检测都会给零。需要更深的导出项才能恢复这份输入。

这说明允许选取奇异但约化的参数时，全部可见内容不能统一地由某个固定有限阶滤过截断恢复。本结论没有把 $b$ 证明成 $X$ 上的代数类，也没有为给定任意有理霍奇类先验提供绝对提升。这里的完整读数在 $X\times T$ 的负循环同调中，与原簇上的贝蒂类代数性仍须区分。
