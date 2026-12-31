# 两级乘法核如何给出含梯度关系的唯一提升

[本地五模块](./NodalKoszul/NKAudit.lean)检验第 56 页前两节的两次交换及第 55 页第 3 节用它得到的泛函提升。取域 $K$ 及任意交换 $K$ 代数 $R$。对三个 $K$ 子空间 $E,B,Z\subset R$，记 $\mathcal K(E,B,Z)$ 表示 $EZ\subset B$ 且
$$
   \ker(E\otimes_K B\longrightarrow R)
       =\operatorname{span}_K\{e\otimes(e' z)-e'\otimes(e z)\}.
$$
右边的 $e,e'$ 遍历 $E$，$z$ 遍历 $Z$。各空间乘积按乘积的线性张成。没有有限维假设。

## 1　已形式化的两条主式

设 $UL\subset Z$、$(EU)Z\subset B$。则
$$
       \mathcal K(U,B,E(UL)),\quad\mathcal K(E,UB,U(UZ))
         \quad\Longrightarrow\quad\mathcal K(EU,B,Z).
$$
这是 [NKKernel.lean 中的 exact_transfer](./NodalKoszul/NKKernel.lean)，直接断言张量乘法核相等。证明先把任一与交换关系相容的双线性函数改排成 $U$ 和 $B$ 两个变量，值在 $E$ 的线性映射空间内。对一份交换使用两次不同的中间首项替换，先降到普通的 $U$ 乘法，再降到 $E$ 乘法。[NKSwap](./NodalKoszul/NKSwap.lean) 和 [NKTransfer](./NodalKoszul/NKTransfer.lean) 对无减法的交换半环已经证明这部分。对域用向量空间的线性延拓与分离恢复真正的张量核。

再给 $G\subset B$ 和任意 $K$ 向量空间 $V$。若 $f:EU\times R\to V$ 双线性，满足
$$
           f(w,w'z)=f(w',wz),\qquad f(w,G)=0,
$$
则有唯一的 $g:(EU)B\to V$ 线性，满足
$$
               g(wb)=f(w,b)\quad(b\in B),\qquad g((EU)G)=0.
$$
这是 [NKHiggs.lean 中的 solve](./NodalKoszul/NKHiggs.lean)。它确实调用前一条张量核等式。

## 2　几何的代入范围

在第 56 页取 $E=H^0(I(sH))$，$U=H^0(\mathcal O((d-s)H))$，$B=P_{p,a}$，$Z=P_{p-1,a-1}$，
$$
       L=H^0(K_M(((p-2)d+s)H)\otimes I^{a-1}).
$$
用 $H$、$K_M$ 的有理标架后可把这些空间放进同一函数域。第 56 页的几何手证提供两个输入核等式、$EU=W$ 和各系数空间的高次乘法满射。第 55 页取 $a=e-2$，$G=J_{p-1,e-3}$，于是 $(EU)G=J_{p,e-2}$ 为松一阶分母。若 $f$ 原先仅在 $W\times B$ 给出，在 $R$ 中为 $B$ 选线性补空间，第二变量在补空间置零即可。实际符号的 $-p$ 因子可最后统一除去。

这些几何输入、单值、周期与 Abel–Jacobi 比较仍为手证。Lean 内核范围止于上述两条代数结论。

## 3　复放

[审计记录](./NodalKoszul/AUDIT.txt)列出 Lean 4.37.1、依赖版本及模块哈希。在 NodalKoszul 目录用 Python 执行以下命令，把末参数改成对应固定依赖根。

~~~text
python verify.py --packages PATH_TO_LAKE_PACKAGES
~~~

[复放脚本](./NodalKoszul/verify.py)在独立临时目录以 --trust=0、-j1 和警告视为错误重编译五个模块，检查二十一条声明所用公理仅在标准三项内。另一次只读观察检查二十条实际证明依赖路径。局部五个模块分别通过回放，最后对 NKAudit 再用 leanchecker --fresh，均已通过。
