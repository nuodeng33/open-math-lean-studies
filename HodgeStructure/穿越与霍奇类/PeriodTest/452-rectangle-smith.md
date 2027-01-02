# 452　任意多批两类行列式的整数格与全部 Smith 因子

取 $d\ge l\ge1$，$N=d+l$。在自由整模 $H$ 中依次排一组基
$$
                 u_1,\ldots,u_l,\ b_1,\ldots,b_{d-l},
                               \ w_l,\ldots,w_1 .
$$
取非零整数 $t$，记 $v_i(t)=u_i+t w_i$，
$$
      U=u_1\wedge\cdots\wedge u_l\wedge b_1\wedge\cdots\wedge b_{d-l},
                       \qquad V_t=v_1(t)\wedge\cdots\wedge v_l(t).
$$
外幂进入有序张量的约定见 [450](./450-two-volumes.md)。固定两种体积各自的份数 $a,b\ge0$，总位置数 $r=ad+bl$。在 $H^{\otimes r}$ 取 $a$ 份 $U$ 和 $b$ 份 $V_t$ 全部不交位置积的整张成 $D(t)$，其有理张成与整张量格的交记为 $D(t)^{\mathrm{sat}}$。

**工作定理。** 记 $m=\min(a,b)$。取遍 $\mu_1\ge\cdots\ge\mu_l\ge0,\ \mu_1\le m$，对每份 $\mu$ 记
$$
      \lambda(\mu)=
          (a+b-\mu_l,\ldots,a+b-\mu_1,
                         a^{d-l},\,\mu_1,\ldots,\mu_l).
$$

这里 $a^{d-l}$ 表示 $d-l$ 份 $a$。则
$$
      D(t)^{\mathrm{sat}} /D(t)
        \ \simeq\ \bigoplus_{\mu}
                \big(\mathbf Z/|t|^{|\mu|}\mathbf Z\big)^{f^{\lambda(\mu)}} ,\tag{1}
$$
$f^\lambda$ 为形状 $\lambda$ 的标准表数。包括因子一在内，各份标准表一一给出两个格的同时对角基。

## 一　构造可以分母约尽的一个块

按上列整基的顺序取完整体积 $\Omega\in\bigwedge^N H$。记算子
$$
          R_t(u_i)=R_t(b_j)=0,\qquad R_t(w_i)=v_i(t).
$$
对有序 $N$ 个槽，取 $i$ 元位置集 $I$，$0\le i\le l$。令
$$
             M_I(t)=\left(\prod_{k\in I}R_t^{(k)}\right)\Omega .
$$
如 450，记 $e_J(t)$ 为 $J$ 中放 $V_t$，补集放 $U$，乘排序 $(J^c,J)$ 之号。则
$$
                   t^{l-i}M_I(t)=\pm\sum_{J\supset I} e_J(t).          \tag{2}
$$
因 $U\wedge V_t=\pm t^l\Omega$，施加算子后 $U$ 的位置被杀而 $V_t$ 的位置乘 $t$。这同时证明 $M_I(t)$ 在相应有理张成内。

## 二　标准表给出的整数张量

对每枚标准表 $T$，按其列分配位置。令 $\mu'_j=\#\{i:\mu_i\ge j\}$。为 $1\le j\le m$ 配两列，长短分别为
$$
                   d+\mu'_j,\qquad l-\mu'_j .
$$
空列允许。另有 $a-m$ 枚长 $d$ 的单列及 $b-m$ 枚长 $l$ 的单列。这些列长排序恰给 $\lambda(\mu)$ 的共轭分拆，由各行计数立见。等长列按预先给定的一种顺序分配即可。

每两列合用一份 $M_I(t)$，$I$ 是短列所用的位置。长 $d$ 的单列用 $U$，长 $l$ 的单列用 $V_t$。各块内部位置按自然次序读，按位置嵌回，得到 $Z_T(t)$。式 (2) 给出
$$
           Z_T(t)\in D(t)^{\mathrm{sat}},\qquad
                       t^{|\mu|}Z_T(t)\in D(t).                       \tag{3}
$$

**单位首项。** 给整基张量词先比较各个 $u_i$ 的总出现次数，按 $i=1,\ldots,l$ 的次序作字典序，较多数在先。若次数向量相同，再按张量词本身的字典序，使用页首的基顺序。对 $Z_T(t)$，第一个非零词就是把每个位置的行号换成同号整基向量，系数为正一或负一。

对单列这是显然的。对一个配对，短列长 $i$。完整体积在这 $i$ 处只可先选 $i$ 枚不同的 $w$，设下标集为 $S$。余下长列恰是全部 $u,b$ 和下标不在 $S$ 的 $w$。故最高次数要求 $S=\{1,\ldots,i\}$，且在短列全部取 $u$。此时短列正好用整基前 $i$ 个，长列正好用整基前 $N-i$ 个，因为 $w$ 在基中倒排。各列最先的词由每列按行号递增取到，恰一项且系数为单位。各块次数相加，字典序可加，故只可能各块都取首组次数。位置不交，再各自取首词即得全表首词。

行号词唯一确定标准表及其形状，只要把每个行号所用的位置从小到大排回该行。故所有 $Z_T(t)$ 不仅线性独立，而且它们自己张成一个饱和格，因取所有首词坐标得到三角整矩阵，对角元均为单位。

## 三　核对个数

有理上 $u,b,v(t)$ 组成基，故按哪些槽用 $V_t$ 互相独立。对每一分配两侧各按 [451 第三节](./451-complete-canonical.md) 的初等行列式整理，得
$$
            \operatorname{rk}D(t)=\binom{r}{bl}f^{(a^d)}f^{(b^l)}
                                =\sum_\mu f^{\lambda(\mu)} .           \tag{4}
$$
为说明后一个等号，按 [Stembridge, *Multiplicity-Free Products of Schur Functions*, §2，第114–115页及第117页 (iv)](https://deepblue.lib.umich.edu/bitstream/handle/2027.42/41839/26-5-2-113_10050113.pdf%3Bsequence%3D1#page=3) 的乘积与斜图的内积恒等式，展开 $s_{(a^d)}s_{(b^l)}$。若 $a,b$ 有零则结论直接。否则取非零系数的形状 $\lambda$，必含 $(a^d)$，且 $\lambda/(a^d)$ 各列高度至多 $l$，因为相应 Littlewood–Richardson 表只用到 $l$ 行号且列严格。故 $d\ge l$ 时，伸出右侧的图只在前 $l$ 行，伸出下方的图只在原来的 $a$ 列。记它们分别为 $\delta,\mu$。两块行列均不相交，所求系数为
$$
           \langle s_\delta s_\mu,s_{(b^l)}\rangle
                           =\langle s_\delta,s_{(b^l)/\mu}\rangle .
$$

后者要求 $\mu\subset (b^l)$，且把矩形补图旋转半圈后恰为 $\delta$，此时系数一，否则零。因为旋转半圈不改变斜 Schur 函数，可直接反转字母表再用对称性。故所出现的形状及系数恰为所列。两侧取每个字母都用一次的 $x_1\cdots x_r$ 系数，正是 (4)。

## 四　同时给两张整基

由首词与 (4)，$Z_T(t)$ 构成 $D(t)^{\mathrm{sat}}$ 的基。取 $t=1$，据 (3)，它们也是 $D(1)$ 的基。对整模施 $w_i\mapsto t w_i$，固定 $u_i,b_j$，并在全体张量位置同时作用。它在有理数上可逆，且按生成元把 $D(1)$ 恰好送到 $D(t)$。由式 (2) 或直接由完整体积展开，它把每枚 $Z_T(1)$ 送到 $t^{|\mu|}Z_T(t)$。因此 (3) 的第二批恰给 $D(t)$ 的整基，证得 (1)。

这里无需假定在单侧位置上能整分裂两套基。特别 $t=2$ 时得到的二幂恰为这一不整分裂在所取体积张量上的全部代价。
