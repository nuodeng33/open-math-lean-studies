# 六点赋值表和任意特征下的零核

配读[截面比较](../FrattiniSource/README.md)和[六点例子](../FrattiniSource/03-只需交比坐标的秩与一个六点实例.md)。在本目录执行 `python verify.py`。Lean 4.37.1 使用自带环境，临时目录全部重编，检查 14 个声明、公理和 3 条证明项路径，逐模块回放及入口 fresh 通过。详见[核验记录](./AUDIT.txt)。

[Mark](./PairedSections/Mark.lean) 在一般整数模上证明变换有限差、无穷远坐标与常数方向的恢复公式，包含特征二。[Weigh](./PairedSections/Weigh.lean) 内 `rows_prime` 核对所列素数的有限试除，`entry_ok` 核对全部九十个赋值的整除和下一次幂不整除。主定理 `all_primes` 直接从计算赋值定义的十行得到任意交换环上的零核结论。

具体而言，将每行乘对应有理素数 $p$。在特征 $\ell$ 的域中，$p=\ell$ 行自动为零，其他行的零值与原行完全相同。于是一个证明就同时处理是否要删去 $\ell$ 本身的所有情况。Lean 不需要调用外部的行列式程序。几何输入和投影到 Hodge 类等全局结论仍是数学手证。
