# 十五条边的整数切集从原始整系数到唯一许可的三对三分拆

[四模块 Lean 复放](./SixCut/SCAudit.lean)给第 88 页第 3 节的数值核一个较短证明。不必单列 Hodge 指数和 $d$ 的偶性。本页写 $a=hD$，$b_{ij}=E_{ij}D$，$l=LD$，$d=D^2$，$s$ 是极小失秩子集大小。为避免无序边取向，模块将两方向都求和，对角填零。

按第 88 页第 1 节，整除子由 $h,E_{ij},R_i$ 生成，$R_i$ 系数写成 $t_i$。于是
$$
      a-\sum t_i\in2\mathbb Z,\qquad
                 b_{ij}-t_i-t_j\in2\mathbb Z.
$$
令 $I$ 为奇数 $t_i$ 的指标，$c=|I|$。逐项 $o_{ij}={\bf1}_{i,j\text{ 分居两侧}}$ 满足
$$
             2b_{ij}-b_{ij}^2\le o_{ij}\le b_{ij}^2 .
$$
由六行各自的和不超过 $a$，以及两项总和恒等式，得
$$
  2a\le l,\qquad
  10a-a^2-2(l-d)\le c(6-c)\le a^2-2d.
$$
当 $a\ge1,l\le10,d\ge0,l-d\le s\le6$ 时，左界先排除 $a\ge4$。$a=1,2$ 利用 $a\equiv c\bmod2$ 及整数范围排除。故 $a=3$，两边同时等号，$c=3,l=s=6,d=0$。每条边的两个非负差额都得逐项为零，故 $b_{ij}=o_{ij}$。

[SCClassify](./SixCut/SCClassify.lean) 从 $t_i$ 的上述整条件开始，不把允许的奇边数直接作为结论传入。[SCEdges](./SixCut/SCEdges.lean) 和 [SCNumerical](./SixCut/SCNumerical.lean) 逐次计算整表总和、分支和逐边恢复。没有形式化覆盖解消、二秩丛的出现、固定曲线处理及消失球的搬运。

[审计记录](./SixCut/AUDIT.txt)含四个模块的哈希。Lean 4.37.1 在临时目录中 --trust=0、-j1、警告报错重编，十七项声明限于标准三公理，十五条证明依赖路径、四个本地模块的回放和 leanchecker --fresh SCAudit 均通过。可用 [verify.py](./SixCut/verify.py) 重新核查，参数 --packages 指向固定版本的 Lake 依赖目录。
