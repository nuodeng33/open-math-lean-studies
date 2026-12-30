# 199　恰到临界阶时须在 Y 上支配一个射影空间

沿[198](./198-full.md)的假设，令最大分歧指数恰好是 c。对 Y 上方每枚 $e_B=c$ 的素除子 B，在其离散赋值环取局部参数 s。写
$$
               t=s^c b+O(s^{c+1}),\qquad
                u_i=s a_i+O(s^2),
$$
其中 b、$a_i$ 记录剩余域 $k(B)$ 中的系数，$b\ne0$。这里先在底上取一份普通标架，尚未乘上自由标架坐标 w。令
$$
             \Theta(a)=\sum_i(-1)^{i-1}a_i\,
                  da_1\wedge\cdots\widehat{da_i}\cdots\wedge da_c.
$$

**结论。**
$$
        \sum_{B:\,e_B=c}\operatorname{Tr}_{k(B)/k(Y)}
                        \bigl(b^{-1}\Theta(a)\bigr)\ne0 .           \tag{1}
$$
特别，至少一枚这样的 B 给出支配有理映射
$$
                         B\dashrightarrow\mathbf P^{c-1},\qquad
                   [a_1:\cdots:a_c] .                              \tag{2}
$$
这里射影坐标是同一枚素除子的 c 个首项，不能把来自不同分支的坐标拼在一起计算支配性。

证明由第 198 份只剩 $\nu=0$ 的测试，分歧阶低于 c 的分支没有贡献。固定一枚 $e_B=c$，把剩余域嵌入几何泛点并取 $\rho=t^{1/c}$。对每一枚 c 次单位根 $\zeta$，对应局部支上
$$
             \widehat u_i=\rho\,\zeta\,w b^{-1/c}a_i+O(\rho^2).
$$
微分楔积中恰一项取 $d\rho$，余下 $c-1$ 项至少各带一个 $\rho$。因 $dt=c\rho^{c-1}d\rho$，常数项只能使用所列首项，每个局部支贡献
$$
                    c^{-1}\Theta(\zeta w b^{-1/c}a)
                          =c^{-1} w^c b^{-1}\Theta(a) .
$$
最后的等式由 $\Theta(fa)=f^c\Theta(a)$ 对任一非零函数 f 成立得出。含 $df$ 的项由交替性抵消。因此自由标架的 $dw$ 此时自动不贡献。对 c 枚根求和再对剩余域嵌入求和，这就给出 (1)，不同局部参数的选择同样相消。

若 $a_j\ne0$，则 $\Theta(a)$ 正比于 $a_j^c$ 乘全部 $d(a_i/a_j)$ 的外积，$i\ne j$。特征零时外积非零正是这些函数代数独立。由 (1) 至少有一份 $\Theta$ 非零，即得 (2)。
