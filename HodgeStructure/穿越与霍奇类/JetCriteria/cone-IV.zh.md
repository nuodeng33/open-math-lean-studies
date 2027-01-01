# 锥面取值四　有限平坦共同覆盖同时保持和反射全部混合幂的有理霍奇猜想

沿[一](./cone-I.zh.md)–[三](./cone-III.zh.md)，给任意固定的额外光滑射影簇 $T$。取每份 $d_i\ge3$，$X$ 很一般。用 $Z=\prod_i Z_i$，记 $v=\dim V$。

**奇数维 $n$ 时，有以下逐份联合的等价。**
$$
 \boxed{
  \ \forall m\ge0,\ \mathrm{HC}(T\times X^m)
         \ \Longleftrightarrow\
   \forall m_1,\ldots,m_t\ge0,\
       \mathrm{HC}(T\times\prod_i Z_i^{m_i})\ } .                      \tag{1}
$$
这里两侧各自的全称量词仅辖同侧。每一枚 $f_i$ 都是实际有限平坦满射。因此还可对任何给定有限批不同维输入，先乘射影空间升到同一正奇维，再作一次构造。反向实际取回时同样可去掉射影空间。

**偶数维 $n$ 时**，取 $v\ge5$ 且 $V$ 有两种以上霍奇型，例如所有 $d_i=d$ 充分大。则每个 $m<v$，有
$$
 {\rm HC}(T\times Z^m)
       \ \Longrightarrow\ {\rm HC}(T\times X^m)
       \ \Longrightarrow\
  {\rm HC}(T\times\prod_i Z_i^{m_i})\qquad(\sum_i m_i\le m).         \tag{2}
$$
在 $m=v$ 开始可能需要额外实现一枚霍奇线 $\bigwedge^v V$。下文会给出准确条件。

## 一　由四点到全部阶

这是[多点关联第二份](./cone-II.zh.md)与主册第 1461 份、相邻研究第 299 份的李代数论证的结合，列出核心步骤。设 $\mathcal G$ 为单值在 $V_\mathbb C$ 上的代数闭包。
由 (4) 在二点及四点成立，$\operatorname{End}_{\mathcal G}(V_{\mathbb C}^{\otimes2})$ 等于全交型群 $K$ 的同一交换子。由变分半单性 $\mathcal G$ 约化，故 $\mathfrak g\subset\operatorname{End}(V_\mathbb C)\simeq V_\mathbb C^{\otimes2}$ 有 $\mathcal G$ 等变投影，投影亦 $K$ 等变。因此 $\mathfrak g$ 是 $\mathfrak k$ 的理想。

若 $V\ne0$ 且单值有限，有限平展换底后 $V$ 由[固定部分定理](https://www.jmilne.org/math/xnotes/Seattle2.pdf#page=28)成为常值霍奇结构，原单值遂保持每个复型。奇权有至少两个共轭型，偶权在所述条件下也有至少两个型，与绝对不可约矛盾。因此 $\mathfrak g\ne0$；由辛群或 $v\ge5$ 时正交群李代数的简单性，
$$
               \mathcal G^\circ=\begin{cases}
                         {\rm Sp}(V_\mathbb C)& n\text{ 奇},\\
                         {\rm SO}(V_\mathbb C)& n\text{ 偶}.
                        \end{cases}                                  \tag{3}
$$
奇维 $V=0$ 时直接略过变动项。

很一般点上全部有理霍奇张量在该连通群下固定。具体说，对所有所需的极化张量变分同时用[Cattani–Deligne–Kaplan 的霍奇轨迹定理](https://webusers.imj-prg.fr/~claire.voisin/Articlesweb/hodgeloci.pdf#page=35)。可剔除可数个非支配轨迹的像，使每一枚该点的有理霍奇类沿任何路径仍为霍奇。乘固定分母后，闭路轨道在整格中，极化在中间型上定号，故轨道有限，得连通群不变。

## 二　真正出现的循环

按[辛与正交张量不变量](https://arxiv.org/abs/1207.5889)及[特殊正交补项](https://arxiv.org/abs/1612.03998)，奇维所有阶及偶维中变动位置数小于 $v$ 时，只需两两配对，记相应逆交型为 $\psi$。 所有生成项有理，若存在关系可取有理子基。各配对为霍奇型 $(n,n)$，故其余 $T$ 及旧位置的系数也是有理霍奇张量。全对角有
$$
                [\Delta_X]=\psi+\psi_O,\qquad
                           \psi_O\in O\otimes O .
$$
以 $[\Delta_X]-\psi_O$ 代替各 $\psi$。展开后，每项由若干份实际对角与一份全旧有理霍奇类组成。旧类由 $T\times A^l$ 上同次有理霍奇类拉回，其中 $l$ 为余下位置数。这只用 $O=g^*H^*(A)$ 和纯可极化霍奇结构半单性。若 $T\times Z^m$ 满足有理霍奇猜想，用射影空间公式及补点便给所有 $l\le m$ 的实际循环来源。这里没有将 $V$ 的投影视作先验代数对应。

反向对给定 $\sum m_i\le m$，选各目标对应的投影，用 $f_i$ 的外积先拉到 $X^{\sum m_i}$，再逐槽推回除以第一份式 (1) 的有限次数。额外单位位置可以补点去除，得 (1)、(2) 的结论。若外部也要求 $T^r$ 的所有幂，只需同时对可数个 $r$ 选很一般值。

## 三　偶维只剩一条变动行列式线

此时 $\bigwedge^v V\subset H^{nv}(X^v,\mathbb Q)$ 为型 $(nv/2,nv/2)$ 的有理线，因为共轭型维数相同。额外的特殊正交张量全由一枚该线的非零向量、配对及槽置换生成。任意两枚体积张量之积已经是配对和。

因此偶维时 (1) 的左侧成立，**当且仅当**右侧成立且 $\bigwedge^v V$ 在 $X^v$ 上有非零实际循环类。必要性由反向取回与限到 $T$ 一点。充分性由第二节同样展开。这一条未对任意 $Z_i$ 自动构造行列式。若取同次 $d$，第三份的秩计算给出首个可能出现此问题的位置恰随 $d^D$ 同阶移动。
