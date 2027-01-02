# 节点本原交十二　不分根的整陈类公式

重算[第三份](./node-primitive-III.zh.md)式 (2)，不经过分式插值。保留 $A\subset F\subset U$、$R=F/A$ 和 $a,r,G,V,S,\delta$；所有公式实际在整 Chow 环中成立。关键只用 Whitney 乘法与射影丛推前。

在 $\mathbf P_T(A)$ 取 $\xi=c_1(\lambda^\vee)$，令 $B=A/\lambda$。用形式变量 $t$ 记总陈类，$c^-(E)=c_{-t}(E)$。所有来自底的系数从符号中省去拉回。写 $s_t(A)=1/c_t(A)$，负次系数按零。记
$$
             K(t)=c^- (A)-(-1)^a c_t(A).
$$
它在 $t^a$ 的系数为零，以上也为零。由 $c_t(A)=(1-\xi t)c_t(B)$ 逐项消去，得到
$$
 \begin{aligned}
  \sum_{i=0}^{a-1}[t^i]K(t)\,\xi^{a-1-i}
     &=\sum_{i=0}^{a-1}\big((-1)^i-(-1)^a\big)
            (c_i(B)-\xi c_{i-1}(B))\,\xi^{a-1-i}\\
     &=2\sum_{i=0}^{a-1}(-1)^i c_i(B)\,\xi^{a-1-i}.
 \end{aligned}                                                        \tag{1}
$$
具体第二项移下标之后，系数相减给 $2(-1)^i$，末端缺少的一枚正好为零。约定 $c_{-1}=0$。

设 $b_j=[t^j]c^-(R)=(-1)^j c_j(R)$。把 (1) 两边乘 $\sum_{j=0}^r b_j\xi^{r-j}$，右边是 $2c_{a+r-1}(\lambda^\vee\otimes(F/\lambda)^\vee)$。由 $\pi_{A*}(\xi^{a-1+r-i-j})=s_{r-i-j}(A)$，得
$$
 \begin{aligned}
    2\pi_{A*} c_{a+r-1}(\lambda^\vee\otimes(F/\lambda)^\vee)
      &=[t^r]K(t)c^-(R)s_t(A)\\
      &=[t^r]c^-(A)c^-(R)s_t(A)-(-1)^a b_r\\
      &=s_r(V)-(-1)^{a+r}c_r(R).
 \end{aligned}                                                        \tag{2}
$$
最后一步因 $c_t(G)c^-(A)c^-(R)=1$。减去 $s_r(V)$ 即得第三份 (1)。全程用整系数，不要求底环为整环，不用二的逆元，也不对某个实际陈根作除法。
