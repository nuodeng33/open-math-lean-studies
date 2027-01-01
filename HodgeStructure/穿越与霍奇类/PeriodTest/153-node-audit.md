# 临界取回中的三段可独立核验代数

NodeCompare 对 150、151 的纤维秩论证及节点的一阶矩阵作 Lean 4.37.1 核验。几何部分仍为独立手证。

## 1　不同单位根和互补秩

NCFactors 直接在不必交换的环上构造一次、二次差商。若 $x,y,s$ 两两可交换，$s^{a+2}=1$ 且 $s-1$ 可逆，则构出的 $H$ 满足
$$
       (x-y)(x-sy)H=x^{a+2}-y^{a+2},\qquad H|_{y=0}=x^a .
$$
此处用 $a+2$ 表示任意至少二的厚度。取 $y=c\lambda N,\ s=d/c$，几何上的互补乘积可直接改用这份多项式。

NCRank 的 NodeCompare.critical 在有限维向量空间上用这份恒等式，并把三个互补秩对各自达到给定下界证明为同时取等。得到两个核均为维数 $q$，乘积核维数 $2q$，两次限制的像恰是对方的核。条件是总维数 $(a+2)q$，$x^{a+2}=y^{a+2}=0$，以及六个秩各自不低于零点值。NCSpecial 的 NodeCompare.specialRanks 在 $x^{a+2}=0$、$\dim\ker x\le q$ 时证明零点下界全部成立，并有
$$
             \operatorname{im} x^a=\ker x^2,\qquad
             \operatorname{im} x^2=\ker x^a .
$$
这给出 151 的零点识别所用的核像等式。由半连续性与适当投影得到统一开集这一步仍为手证。

## 2　不要求一阶原标架已经标准

NCAdapt、NCBlock 在任意无二加法扭的环上，使用两项系数对按双数法则相乘。取
$$
                  D=\begin{pmatrix}0&1\\0&0\end{pmatrix},\qquad
                  F_\pm=D+\lambda(B\pm N).
$$
从两个零复合推出 $DB+BD=0$ 及 $DN=ND$。借 $D H+H D=1$ 的显式收缩矩阵，给出同一枚换基 $1+\lambda BH$ 消去两式中的 $B$，并证明 $N$ 是
$$
                 \operatorname{up}(n,T)=\begin{pmatrix}n&T\\0&n\end{pmatrix}.
$$
继而证明存在两枚互逆矩阵 $H_\pm$，使标准化后的 $F_\pm H_\pm=H_\mp D$。这就是同时适配两条反向正合列。

## 3　一次余项不遗漏丛变形

NodeCompare.comparison 还对任意次数 $p$ 和两枚任意环元素 $F,J$ 证明
$$
 \operatorname{diagSum}\!\left(
          [\lambda]\left(H_-^{-1}H_+\right)\cdot\operatorname{up}(F,J)^p\right)
        =-2\,[z]\left((n+zT)(F+zJ)^p\right).
$$
左边先取节点接缝的一阶系数，再取分块对角和。对角和在取底环的迹以前已经成立，全程未将底环假设成交换环。特别右边保留含 $n$ 和 $J$ 的全部有序插入项。由分块式转成 Atiyah 代表、在正规化图中取迹、从实际开曲线的 $K_1$ 回收代数循环，均为 149–151 的手证，不属于此核验包。

## 4　回放

NCBlock、NCAdapt、NCFactors、NCRank、NCSpecial 与 NCAudit 按单线程、信任级别零及警告作错误重建，48 份声明的公理审计只出现标准三公理的子集。从三个核验入口到其余各份声明共有 45 条证明项路径，逐条已查。六个本地模块重放、全依赖独立内核重新检查均通过。文件摘要与回放记录见 NodeCompare/AUDIT.txt。目录内运行

    python verify.py --packages <固定的 Lake packages 目录>

这里只形式化纤维线性代数与不交换矩阵的节点读数。正规化上同调、丛的构造、循环陈特征、解消、代数循环的回收和一般霍奇猜想均不在本包的形式化范围内。
