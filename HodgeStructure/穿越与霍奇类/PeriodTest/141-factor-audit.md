# 循环迹的分解核验范围

目录 KapEval 的 KEExact、KESplit、KETrace 和 KEAudit 从本地源码独立构建。主定理 KapEval.main 给出 135 第三节的模上分解和循环迹等式。系数环为任意交换环。输入是
$$
     0\to U\xrightarrow{i} M\xrightarrow{q} U\to0,\qquad d=iq,\quad
        Nd=dN,\quad qN=qhi q
$$
及两份函数 $\sigma,\tau$。只在与 $d$ 可交换的自同态上要求 $\sigma$ 对减法相容，只对交换 $d$ 与标准双数算子的各对矩阵要求两份函数循环换位。令
$$
             K(a,b)=(dh(a),h(a)+dh(b)).
$$
则存在唯一 $A:U\to U$ 同时满足
$$
          N=hd+dh+iAq,\qquad
                     \sigma(N)=\tau(K)+\sigma(iAq).
$$
其中 $K$ 是 135 的常变形算子 $dh+\epsilon h$。KEExact 在不预先选择短正合列分裂的前提下构造唯一 $A$。KESplit 给显式矩阵、两边的交换、乘积及余项。KETrace 组合得到主定理。仿射开上的模分解由唯一性相容，从而可手动推广到几何上的层。这里没有将整体截面取成保持满射的函子。

本地使用 Lean 4.37.1、单线程、信任级别零、警告作错误。17 份声明公理审计通过，仅用标准三公理的子集。主定理到其余各份的 16 条证明项路径已查。四模块重放及独立完整内核重放均通过。详见 KapEval/AUDIT.txt。运行方式为在目录中执行

    python verify.py --packages <固定的 Lake packages 目录>

核验不包含从几何到上述函数的加性、循环性、图层的普通微分取值、谱分解的陈特征公式，以及后续 GIT 论证。这些仍为手证。
