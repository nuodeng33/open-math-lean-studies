# 同时共轭的二次与三次测试，任意域上的 Lean 证明范围

本份对应 [183](./183-quadratic-test.md)。取非空有限坐标集 $H$，$h=|H|$，以及有限标号集 $S$。以下 $K$ 为任意域，不要求特征零或代数闭。输入为 $S$ 标号的 $h$ 阶矩阵组。定义 $I_d(A)$ 为所有总次数至多 $d$、在 $A$ 的整个 $K$ 有理同时共轭轨道上消失的多项式。这里不取轨道闭包的 $K$ 点来定义。

**已在 Lean 中证明的两条结论。**

* 对任意两组 $A,B$，$I_{h^3}(A)=I_{h^3}(B)$ 当且仅当存在一枚可逆的 $K$ 矩阵 $g$ 使每个 $B_sg=gA_s$。见 [classify](./OrbitClassify.lean)。因此可见不可分解和非半单情形，不以共同特征值代替同构。
* 对任意一族 $K$ 值点，若其中每两个非空多项式主开都相交，且 $I_{h^2}$ 在整族不变，则任意两点同时共轭。见 [constant_family](./OrbitFamily.lean)。主开相交条件直接写为 OpensMeet，一般的分点情形并不满足这个前提。

## 一　实际内核路线

[OrbitRank](./OrbitRank.lean) 取一份非零 $x$ 在锚点交织方程 $L_0$ 的核中，由秩分解
$$
                  L_0=UV,\quad F U=1,\quad V G=1
$$
造出关于新交织方程 $L$ 的多项式解候选
$$
        w(L)=\det(FLG)x-G\operatorname{adj}(FLG)FLx .
$$
它在锚点就是 $x$，而对所有能经由同一维数 $r$ 分解的 $L$ 都满足 $L w(L)=0$。后者由 $\operatorname{adj}(AB)=\operatorname{adj}(B)\operatorname{adj}(A)$ 得出，无须假设 $FLG$ 可逆。$r<h^2$ 因锚点核中已有非零向量。

[OrbitDegree](./OrbitDegree.lean) 用逐列 Cramer 公式和多元多项式总次数给出 $\deg w\le r$。[OrbitMap](./OrbitMap.lean) 验证环同态下的专门化。[OrbitTransfer](./OrbitTransfer.lean) 由锚点族上的因式分解，先把所有输出方程 $Lw=0$ 以 $r+1\le h^2$ 次数送到另一族，再用 $\deg\det(w)\le hr<h^3$ 使另一族至少一枚解可逆。这里的 $w$ 以 $h\times h$ 表重排后取行列式。

[OrbitPencil](./OrbitPencil.lean) 直接写出 $P\mapsto(A'_iP-PA_i)_i$ 的各项，验证一次次数、恒等输入及换基作用。其余两份主文件如上。二次版本只需较低次数的 $Lw=0$ 在另一点成立，行列式非零是在同族中用主开相交取得。

## 二　审计及界限

Lean 4.37.1 的八个模块在空临时目录按 `--trust=0 -j1 -M 3200 -DwarningAsError=true` 重编，通过二十八项声明的三公理白名单检查、三十六条指定证明项引用路径、全部本地模块回放和 `leanchecker --fresh OrbitAudit`。路径检验在单独的观察文件中运行，不被主定理导入。复跑命令为 `python orbit-replay.py --packages <.lake/packages>`。

[审计入口](./OrbitAudit.lean) · [引用路径](./ORBIT-PATHS.txt) · [复跑脚本](./orbit-replay.py) · [实际记录](./ORBIT-VERIFIED.txt)

这里从多项式消失空间本身开始核验，未在 Lean 中生成第 183 份的双向张量表，也未形式化射影底上的除子、开部和陈特征论证。第 178 份以后的代数几何仍是手证，不能将上述回放说成一般霍奇猜想或者 K3 行列式的核验。
