# 两条极化行的精确核验

Lean 4.37.1。主定理为 ChowRows.recover。只用下面五份本地模块，另有只读证明项检查 PATHS.txt、回放脚本 verify.py 与实录 AUDIT.txt。**核验的是两条导子恒等式以及从它们恢复目标向量的公式。** 它不包括全体表示的分解、Koszul 正合、代数几何消失或霍奇类的代数性。

* ChowRows.lean 在带两枚有理导子的域内取三列 $w,x,y$。导子 $D$ 以第二行替换第一行，$E$ 以第三行替换第二行。每列的变换规则写入 Col。$L=[xy]$，$T=\det(w,x,y)$，$C=[wy]x_1$，交换 $x,y$ 得 $B=[wx]y_1$。
* ChowJet.lean 逐阶求出 $J C^n/L$ 的混合导数，$J$ 由两导子消去。包含 $D^2 E$ 与 $DED$，不交换两导子。
* ChowSwap.lean 验证两条行作用在一份分子时得到的值。各行系数均已清除有理数分母。
* ChowRecover.lean 把两份分子合成 $u_{a,n}=T^a(C^n-B^n)/L$，得到两条独立读数。recover 从 $u_{a+1,n},u_{a,n+1}$ 直接给出 $T^{a+1}B^n$。全称量词为 $a\in\mathbb N,\ n\in\mathbb N_{>0}$，假设 $x_1 y_1 L\ne0$。取独立坐标的有理函数域即可应用，回到多项式环用其嵌入分式域的单射。
* ChowAudit.lean 对 39 个定义和定理作逐项公理审计。38 条依赖路径从主定理的证明项自动读取，限制在本地命名空间。回放同时覆盖五个本地模块及以审计模块为目标的一次 fresh 检查。

复核命令为 `python verify.py --packages <Lean 工程的 .lake/packages 目录>`。脚本检查工具链与依赖提交，用独立临时目录编译本地模块并调用 leanchecker。所需依赖须已编译。数学论证的其余范围请依各份手证单独评阅。
