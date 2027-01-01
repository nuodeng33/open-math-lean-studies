# 将弗罗贝尼乌斯迭代截成多项式且保持微分的额外整除

沿用[第 68 份](./68-frobenius-control.zh.md)的单生成有限 étale 图。仍记 $Q=\ell^b$。计费采用生成元 $x_i,x_i^{-1},1/D,y$ 的多项式次数。以下的“微分误差”是普通相对微分的误差，不要求对每个系数都以同样高的精度去近似。

## 1　多项式输入

存在只依赖模型的常数 $C\ge1$。对次数至多 $t$ 的整多项式 $P_0$，任意 $i,L\ge0$，均有整多项式 $P_{i,L}$ 满足
$$
 \begin{aligned}
     \deg P_{i,L}&\le Q^i(t+C(L+b)),\\
     \phi^i(P_0)-P_{i,L}&\in\ell^L A^\dagger,\\
     d\big(\phi^i(P_0)-P_{i,L}\big)&\in\ell^{bi+L}\Omega^1_{A^\dagger/R}.
 \end{aligned}                                                     \tag{1}
$$
最后一行额外的 $bi$ 很关键，若直接按各个系数截到 $bi+L$，会多引入一个关于 $i$ 的因子。

对每个环生成元 $z$，可取
$$
        \phi(z)=z^Q+\sum_{j\ge1}\ell^j P_{z,j},\qquad
                 \deg P_{z,j}\le C_0j .
$$
因 $\phi(z)\equiv z^Q\bmod\ell$，且余项在弱完成中。展开一份次数 $t$ 的输入即得
$$
           \phi(P_0)=\sum_{j\ge0}\ell^j A_j,\qquad
                      \deg A_j\le Qt+C_0 j .
$$
对 $i$ 归纳。$i=0$ 取原式。否则只保留 $j<L+b$，再对每份 $A_j$ 用递归参数 $i-1,L+b-j$。被丢弃的部分在再作 $i-1$ 次 $\phi$ 后微分仍自动有 $\ell^{b(i-1)}$，因为 $d(\phi^{i-1}g)$ 在 $d\log x$ 基上含此因子。保留部分的误差乘 $\ell^j$ 后亦符合 (1)。递归项次数为
$$
   Q^{i-1}\big(Qt+C_0j+C(L+2b-j)\big)
          \le Q^i(t+C(L+b))
$$
只需 $C\ge C_0$ 且 $Q\ge2$。因此 (1) 同时对任意深度成立。

## 2　整弱完成输入

对固定 $g\in A^\dagger$，先写成 $g=\sum_{u\ge0}\ell^u g_u$，$\deg g_u\le C_1(u+1)$。略去 $u\ge L$，对其余逐项用 (1) 的参数 $i,L-u$。得到的整多项式 $G$ 满足
$$
  \deg G\le C_g Q^i(L+1),\quad
  \phi^i g-G\in\ell^L A^\dagger,\quad
  d(\phi^i g-G)\in\ell^{bi+L}\Omega^1 .                             \tag{2}
$$
当 $L=0$ 可取 $G=0$。逐个 $d\log x_I$ 系数应用 (2)，对任何固定整弱完成 $a$ 次形式 $\eta$，均可用次数 $O_\eta(Q^i(L+1))$ 的整多项式形式 $G$ 使
$$
              d\big(Q^{-ai}(\phi^i)^*\eta-G\big)
                              \in\ell^{bi+L}\Omega^{a+1}.           \tag{3}
$$
这一步仅对导数补精度，适用于余维任意的光滑图。

## 3　为何这里可用整数付费

下文的近似目标是模 $\ell^m$ 满足 $d\beta\equiv\omega$，只需要 (3)，不需要 $\beta$ 的每个系数都逼近一份给定弱完成形式到 $\ell^m$。尤其允许不同的 $m$ 选取不同的 $\beta$。当 $L$ 很小而 $i$ 很大，这两个问题的简单逐项展开有不同的费用上界。
