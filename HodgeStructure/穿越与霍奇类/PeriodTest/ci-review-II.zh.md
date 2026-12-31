# 非约化完全交的独立复核 II　闭性与降极点的直接恒等式

沿用 I，记 $a_i=\deg Q_i$，$a_*=\max a_i$，$s=m(d-2)$。设
$$
 d>\delta+a_*,\qquad
 L(JS)=0,\quad L((\nabla F))=0,\quad
 M(J^2)=0,\quad M(F_aP)=L(\partial_aP).
$$
这里 $L,M$ 分别只作用在次数 $s,s+d$ 上。对任一可取的 $m$ 标架 $v=(v_1,\dots,v_m)$，令 $g_j=\partial_{v_j}F$，$\tau=\operatorname{Res}_{Q,g}$，体积元自始固定，不随标架变化。$L(P)=\tau(\ell_vP)$，$\ell_v\in(S/J)_\delta$ 唯一，因 $\delta<d-1$。下文暂选任一多项式提升 $\ell$。

## 一　完全交留数的换框

任取方向 $w$，$h=\partial_wF$。因 $\ell h\in (Q,g)$，取齐次分解
$$
                 \ell h=\sum_j U_jg_j+\sum_i C_i Q_i.
 \tag{1}
$$
$U_j$ 次数 $\delta$，由 $g$ 在 $S/J$ 上的正则性，$U_j\bmod J$ 唯一，且随 $w$ 线性。若把 $v_j$ 换成 $w$ 后的标架 $v'$ 也可取，则
$$
                             U_j=\ell_{v'}\bmod J .
$$
具体地，在新旧两组分母的比较中保留所有公共分母，余下一项取 $hg_j$。这仍为参数系。将两个简单分式分别扩大分母到该参数系时，分子分别乘 $h$ 和 $g_j$，差额 $\ell h-U_jg_j$ 属于公共分母生成的理想，故留数一致。保持槽次序所以无额外符号。这避开在 $S/J$ 中约掉 $\ell$ 或把它假设成非零因子。

于是 $\ell_v$ 对一般标架上的每一行分别是线性的，交换两行变号。取一组坐标使全部 $m$ 行子组都可取，开条件有限个，故能同时满足。用这些行逐行替换任一一般标架，混合标架仍一般，可作多线性展开，得到一个唯一的交替 $m$ 形式 $\ell_\bullet$。若替换中有相同行，(1) 直接给出对应的 $U_j=0$，等价地也可先在每行使用相互独立的一般基，做多线性展开后再由换位取同一基。令
$$
          \alpha(v_1,\ldots,v_m)=[\ell_v/\Delta_Q]\in T .
$$
(1) 即 $\theta\alpha=0$，齐次权为 $\delta+m-\sum_i a_i=0$。

## 二　把第二泛函整体展开

下标 $i$ 指第 $i$ 个 $Q$ 分母加一次，下标 $j$ 指第 $j$ 个 $g$ 分母加一次，重复下标就加两次。写 $B_{ji}=\partial_{v_j}Q_i,\ H_{jk}=\partial_{v_j} g_k$，$H$ 对称。各留数均作用于所示分子乘测试多项式 $P$。则
$$
 \begin{aligned}
 M(P)=&
 \sum_{i,j}\tau_{ij}^{Qg}(\ell B_{ji}P)
 +\sum_{j\le k}\tau_{jk}^{gg}(\ell H_{jk}P)
 -\sum_j\tau_j^g((\partial_{v_j}\ell)P).
 \end{aligned}
 \tag{2}
$$
当 $j=k$ 时恰取 $g_j^3$，没有二倍系数。

先试 $Q_iP$。在 $\deg P=s+d-a_i>s+\delta$ 上 $P$ 属于 $(Q,g)$。$M(J^2)=0$ 及 $M(Q_i g_j P')=L(B_{ji}P')$ 给
$$
                       M(Q_iP)=\sum_j\tau_j^g(\ell B_{ji}P).
$$
这与 (2) 右端相同。再试 $g_j P$，右边变成
$$
 \sum_i\tau_i^Q(\ell B_{ji}P)
 +\sum_k\tau_k^g(\ell H_{jk}P)
 -\tau((\partial_{v_j}\ell)P)
 =\tau(\ell\,\partial_{v_j}P)
$$
即一次分部积分。因 $s+d>s+\delta$，全部测试完备。特别地，(2) 不是任意挑选 $M$ 在某个额外补空间上的取值。

## 三　由一次换框得到外微分闭

把 (1) 代入 (2) 中的 $M(hP)$。得到
$$
 \sum_i\tau_i^Q\left(P\sum_j U_j B_{ji}\right)
 +\sum_j\tau_j^g\left(P\left[
       \sum_i C_i B_{ji}+\sum_k U_k H_{jk}-h\,\partial_{v_j}\ell
                         \right]\right).
$$
对 (1) 沿 $v_j$ 求导后，方括号在该 $\tau_j^g$ 里可换成
$\ell\,\partial_{v_j} h-g_j\partial_{v_j}U_j$，因为其余项都含未平方的分母。另一方面，$M(hP)=\tau(\ell\,\partial_wP)$，分部积分的 $\tau_j^g$ 项恰相消。因此
$$
 \sum_i \tau_i^Q(P V_i)=\tau(P T_0),\qquad
 V_i=\ell\,\partial_wQ_i-\sum_j U_jB_{ji},\quad
 T_0=\partial_w\ell-\sum_j\partial_{v_j} U_j .
 \tag{3}
$$
令 $P=Q_iP'$，得 $V_i\in(Q,g)$。其次数 $\delta+a_i-1<d-1$，所以 $V_i\in J$。写 $V_i=\sum_l D_{il} Q_l$，带回 (3)，得 $T_0-\operatorname{tr}D\in(Q,g)$，次数 $\delta-1<d-1$ 使其属于 $J$。$\delta=0$ 时负次数视为零。

而 $\partial\alpha$ 在 $(w,v_1,\ldots,v_m)$ 上的值正是
$$
       [T_0/\Delta_Q]-\sum_i[V_i/(Q_i\Delta_Q)].
$$
在 $T$ 中这等于 $[(T_0-\operatorname{tr}D)/\Delta_Q]=0$。故同时闭。关键是 (2) 先展开整个 $M$，(3) 里不用再乘一份 $\ell$，所以没有 $2\delta$ 的次数损失。由 I 得到非零 $L$ 不可能给出扭曲恰当的 $\alpha$。
