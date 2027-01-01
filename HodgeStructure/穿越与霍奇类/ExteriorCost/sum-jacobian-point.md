# 任意亏格底的阿贝尔和。全部相对位置上构造出最高行的单一代数循环

沿 [301](./sum-jacobian-high.md)。写 $g_0=g(B_0)$，$d=2g_0-2$，$r=2(g(C)-g_0)$，$A=J_B$。对于次数 $j$ 的除子 $D$，记 $\langle D\rangle=[D-jo]\in A$。置
$$
     \kappa=\langle\pi_* K_C-e_*K_{B_0}\rangle
         =\left\langle h K_B+\sum_{x\in B}m_x x\right\rangle,\qquad
        m_x=\sum_{p\in \pi^{-1}(x)}(e_p(\pi)-1).
$$
第二式由 Hurwitz 公式及 $B_0\to B$ 平展。记 $a_r:C^r\to A$ 为按 $\pi$ 后的 Abel 和，$P_r$ 为 $R^{\boxtimes r}$ 乘通常对称。

**工作定理。** 有一份 $a_r^{-1}(\kappa)$ 上维数 $r/2$ 的实际有理循环 $W$，满足
$$
            \boxed{\quad P_r
             =\frac{W\boxtimes W}{\deg_{C^r}(W\cdot W)}
                \quad\text{于 }\mathrm{CH}_r(C^r\times_A C^r)_\mathbf Q .
                     \quad}
\tag{1}
$$
特别在删去 $\kappa$ 后的任何换底上 $P_r$ 的 Chow 作用为零，更高各次不须删点。$r=0$ 时按一点理解。

## 一　实际支撑

取 [302](./sum-jacobian-pfaffian.md) 的有序典范循环 $Z_C,Z_{B_0}$。在 $C^{r+d}$ 令
$$
       W'= \operatorname{pr}_{1,\ldots,r\,*}
           \big(Z_C\cdot
                \operatorname{pr}_{r+1,\ldots,r+d}^*
                              (\nu^{\times d})^*Z_{B_0}\big).
$$
两项按光滑环境对角精细相交，在支撑的交集上取结果。前者固定全部位置的 Abel 和为 $\langle\pi_*K_C\rangle$，后者固定后 $d$ 个位置的和为 $\langle e_*K_{B_0}\rangle$，故推前确实取在 $\kappa$ 纤维内。维数为 $(r+d)/2-d/2=r/2$。令 $W=P_{r,*}W'$ 仍在同一纤维内。

$[W]\ne0$。取 $\nu^*H^1(B_0)$ 正交补的一组基 $w_1,\ldots,w_r$，即 $R$ 在一次上的像的一组基。用 $\boxtimes_i w_i$ 测试 $W'$，302 式 (3) 取 $z=Z_{B_0}$ 给非零。因 $W'$ 对前 $r$ 槽的置换不变，且 $R$ 自转置而在 $w_i$ 上恒等，同一测试在 $W$ 上不变。这一步只用全体 $Z_{B_0}$ 的真实自交，没有把其某枚抽象上同调投影当作有支撑的来源。

## 二　从非零到等式

$P_r$ 自转置，绝对 Betti 像恰为一条中次线，因它取 $r$ 维一次的顶外幂。故 $c=\deg_{C^r}(W^2)\ne0$。按 [296](./sum-finite-convolution.md) 的标记，$W$ 是点 $(\operatorname{pt},\kappa,r/2)$ 到 $D(M)$ 的相对箭头，转置是反向相对箭头。在点上的复合为 $c$，因两外端都是同一固定点，中间精细交可以推到 $C^r$ 再取次数。

另一方面 $D(M)$ 在 $A$ 上的相对卷积可逆，由 301 式 (2)。故其相对自同态环就是卷积单位的自同态环 $\mathbf Q$，只需同乘逆对象即可。于是 $WW^{\mathrm t}/c$ 在 $D(M)$ 上是非零幂等，必为单位。这正给 (1)。因两个输入已在 $\kappa$，该复合就是相对积中的通常外积。

这证明单行点支撑及其实际 Tate 性，不要求临界次的对称积是射影丛，也不要求其 Abel 映射只有孤立临界点。即使在 $b=1$，此式还给 [295](./sum-finite-point.md) 中循环的显式选取。
