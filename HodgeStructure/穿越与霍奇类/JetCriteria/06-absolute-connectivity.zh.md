# 对一般截面，绝对滤过的中间阶可由约化原像唯一读回

本篇采用完整线性系。$n=\dim X\ge3$ 可为奇数。$X,L$ 在可数代数闭子域 $k_0\subset\mathbb C$ 上有定义，$B$ 为 $|L^d|$ 中参数对 $k_0$ 代数独立的光滑截面。$d$ 充分大。对以下任意**固定的有限组**非负整数 $i$ 均有
$$
 H^s(B,\Omega^i_{B/\mathbb Q}(-rB))=0\quad(s<n-1,\ r\ge1), \tag{1}
$$
$$
 H^s(X,\ker(\Omega^i_{X/\mathbb Q}\to\Omega^i_{B/\mathbb Q}))=0\quad(s<n). \tag{2}
$$
在 (2) 中 $B$ 的层沿闭嵌入推前。由此
$$
 \boxed{H^{2a}(F^aD_\mathbb Q(X))\xrightarrow{\sim}
 H^{2a}(F^aD_\mathbb Q(B)),\quad 0\le a\le n-2.}
 \tag{3}
$$
这一方向的连通性有 Nori 的先行工作，参看 [Patel–Ravindra 第 4、5、7 定理](https://www.math.purdue.edu/~patel471/inltv21Feb.pdf#page=2)。这里重证所用范围，保留任意固定外幂和不同绝对底的传递，供后面明确计算相对负循环。没有调用其它关于开部补集的断言。

## 1　统一控制求值核

记 $V=H^0(X,L^d)$，$M=\ker(V\otimes\mathcal O_X\to L^d)$。对固定的向量丛 $E$ 和固定 $j$，有
$$
 H^s(X,E(rdL)\otimes\Lambda^j M)=0\qquad(s>0,r\ge1), \tag{4}
$$
这里 $E(rdL)=E\otimes L^{rd}$。可换成 $M^{\otimes j}$ 证明，因为特征零。取 $X^{j+1}$ 的第零个因子为底，$J$ 为 $j$ 个对角理想 $\mathcal I_{\Delta_{0b}}$ 的张量积，$1\le b\le j$。各因子及其张量积对第零个因子平坦。把其余各槽都扭 $L^d$，在给定 $x$ 处由 $\mathcal I_x L^d$ 的正次上同调消失和 Künneth 知高推前为零，零次推前自然是 $M^{\otimes j}$。于是 $r=1$ 时 (4) 化为 $X^{j+1}$ 上固定层 $J\otimes\mathrm{pr}_0^*E$ 对 $L^{\boxtimes(j+1)}$ 的 Serre 消失。

固定 $e$ 使 $L^e$ 很丰沛。上述证明同时容许把 $E$ 换成有限多个 $E\otimes L^{u-ie}$，$0\le u<e,1\le i\le n$。所以 $E\otimes L^{d+u}\otimes M^{\otimes j}$ 对 $L^e$ 为零正则，给所有 $r\ge1$ 的 (4)。

写 $f$ 为 $B$ 的方程，$Q=M|_B/\mathcal O_B f$。由 (4) 和限制序列，
$$
 H^s(B,E|_B(tB)\otimes\Lambda^j M|_B)=0\qquad(s>0,t\ge2).
$$
由 $0\to\Lambda^{j-1}Q\to\Lambda^j M|_B\to\Lambda^j Q\to0$ 归纳，同式对 $\Lambda^j Q$ 成立。

## 2　绝对微分的层次

先在 $K=k_0(\mathbf t)$ 上的泛截面作相对 $k_0$ 的微分。记完整关联为 $Y\subset X_{k_0}\times\mathbb P(V)$。泛纤维上的 $\Omega^1_{B_K/k_0}$ 是 $\Omega^1_{Y/k_0}$ 的局部化。按向 $X_{k_0}$ 的光滑投影过滤，在换到 $\mathbb C$ 后有两片 $\Omega^1_{X/\mathbb C}|_B$ 与 $Q^\vee$，后者忽略参数点的一条常因子。

因此 $\Omega^i_{B_K/k_0}\otimes_K\mathbb C$ 的片形如
$\Omega^u_{X/\mathbb C}|_B\otimes\Lambda^jQ^\vee$。扭 $-rB$ 后的 Serre 对偶涉及
$$
 E|_B((r+1)B)\otimes\Lambda^j Q,\qquad
 E=K_X\otimes(\Omega^u_{X/\mathbb C})^\vee.
$$
由第 1 节得 (1) 在相对 $k_0$ 的泛点形式上成立。为得到绝对形式，先在 $K$ 上把 $\Omega^1_{k_0/\mathbb Q}$ 的常子层加回，继而延域到 $\mathbb C$ 时加入 $\Omega^1_{\mathbb C/K}$ 的常商层。传递短正合列在左端单射，因这些域扩张在特征零可分，且 $X_K,B_K$ 对 $K$ 光滑。对外幂取有限滤过并用常空间可换出上同调，即得 (1)。

## 3　相对对的最上一项

先仍在 $K/k_0$ 上论证。$X_K$ 的形式按 $X$ 槽的个数过滤，$B_K$ 用上节的过滤。对应的分次映射换到 $\mathbb C$ 后为
$$
 \Omega^u_{X/\mathbb C}\otimes\Lambda^j(V/\mathbb C f)^\vee
 \longrightarrow
 \Omega^u_{X/\mathbb C}|_B\otimes \Lambda^j Q^\vee .
$$
逐片满射，因而可逐片检查核。记 $V'=V/\mathbb C f$，$j\ge1$ 时去掉固定的 $\Omega^u_X$ 因子，核 $D_j$ 有正合列
$$
 0\to\mathcal O_X(-B)\otimes\Lambda^j(V')^\vee
 \to D_j\to\mathcal O_B(-B)\otimes\Lambda^{j-1}Q^\vee\to0.
 \tag{5}
$$
最后一箭头来自 $0\to Q\to V'\otimes\mathcal O_B\to\mathcal O_B(B)\to0$ 的对偶。$j=0$ 的核仅为 $\mathcal O_X(-B)$。

扭回 $\Omega^u_X$，低于 $n-1$ 的上同调由负扭消失和第 2 节直接消失。剩下 $s=n-1$ 需 (5) 的连接单射。这个连接先经右端包含到 $\mathcal O_B\otimes\Lambda^j(V')^\vee$，再作 $X$ 上标准限制序列的边界。由 Serre 对偶及伴随公式，只需满射
$$
 H^0(X,E(B))\otimes\Lambda^j V'
 \longrightarrow H^0(B,E|_B(2B)\otimes\Lambda^{j-1}Q),\quad
 E=K_X\otimes(\Omega_X^u)^\vee .
 \tag{6}
$$
该映射在 $B$ 上就是与求值作收缩。

由求值序列的外幂和 (4)，有满射
$$
 H^0(X,E(B))\otimes\Lambda^j V
 \to H^0(X,E(2B)\otimes\Lambda^{j-1}M).
$$
右边限制到 $B$ 满射，因 (4) 也控制一次正扭。再用第 1 节对 $Q$ 的消失知商到 (6) 的目标仍满。复合经过 $\Lambda^j V'$，因为 $f$ 在 $B$ 上求值为零且其在 $M|_B$ 中的像也被 $Q$ 杀掉。故 (6) 成立。由此得 (2) 在相对 $k_0$ 的形式上成立。加回两组常底形式时，源和目标相同次数的常方向映射为恒等，核的各片仍为前述核张量常空间，故 (2) 成立。

## 4　从单片到滤过复形

考察 $F^aD_\mathbb Q(X,B)$。其形式次数 $i\ge a$ 的项正是 (2) 的核。总次数 $2a$ 及 $2a+1$ 时，层上同调次数至多为 $a+1\le n-1$，故这两次全消失。只需对有限个 $i\le2n$ 同时选大 $d$。相对长正合列给 (3)。

此结论并不说复系数限制也是同构。本原部分在普通限制中会消失，正是额外的底微分保留了信息。
