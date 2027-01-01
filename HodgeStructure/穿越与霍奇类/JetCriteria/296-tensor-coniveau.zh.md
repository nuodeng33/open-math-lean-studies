# 296　任意有限态射和任意奇偶维数的变动张量余级递推

沿 [295](./295-through-separation.zh.md)。令 $A$ 为任意预先固定的纯有效可极化有理霍奇结构，$M^b$ 表示两个型指标都至少 $b$ 的最大有理子霍奇结构，负指标时取全体。对同一很一般 $U$，所有 $1\le l\le m$、整数 $b$，有精确公式
$$
\begin{aligned}
  M^b(A\otimes V^{\otimes l})
       ={}&M^b(A)\otimes V^{\otimes l}\\
          &+\sum_{\substack{1\le u<v\le l\\ R}}
             \Delta_R^{\,u,v}\boxtimes
                     M^{b-n}(A\otimes V^{\otimes(l-2)}).             \tag{1}
\end{aligned}
$$
右侧的 $\Delta_R$ 为 [292](./292-many-incidence.zh.md) 的投影配对，插入所标的两枚**输出**位置。只有一槽时第二行为空。结论不要求母簇或 $A$ 已具备任何来源的几何余级实现。

## 一　跨侧项

令 $P$ 为左侧的极化正交投影。按 [291](./291-moving-coniveau.zh.md) §一，在很一般点由霍奇轨迹定理与最大性，$P$ 为单值等变。平移到 295 选定的参数后，它仍为霍奇自同态且像的型指标仍均至少 $b$。因 $A$ 为常值，按 292、295 可在有理数上写
$$
                 P=\sum_\lambda A_\lambda\otimes P_\lambda+Q,
$$
其中 $P_\lambda$ 为各跨侧排列并标记各同像分量的算子。$Q$ 是带内部边的图与 $A$ 上任意有理线性自同态的张量和。所有图均为平坦霍奇算子，这份分解可按路径取回。不需要 $Q$ 内部各图线性无关。

限制输入到 $A_\mathbb C\otimes(V^{0,n})^{\otimes l}$。此时 $Q$ 为零，全部 $P_\lambda$ 的限制线性无关且各自保型。故 $P$ 保型迫每个 $A_\lambda$ 保型。若 $\alpha\in A^{i,j}$ 且 $i<b$，这整个 $\alpha\otimes(V^{0,n})^{\otimes l}$ 的像为零，故每份 $A_\lambda(\alpha)=0$。再用 $(V^{n,0})^{\otimes l}$ 得 $j<b$ 时也一样。这证明
$$
                            A_\lambda(A)\subset M^b(A).
$$

## 二　有输出内部边的项

由上节，$Q$ 本身也是霍奇自同态，且其像的两个指标均至少 $b$。按图定义，其像包含于下列霍奇态射的像
$$
             \bigoplus_{u<v,R}
                   (A\otimes V^{\otimes(l-2)})(-n)
                           \longrightarrow A\otimes V^{\otimes l}.
$$
各项的映射就是乘上 $\Delta_R^{u,v}$ 再重排。即使若干个输出来源相交，该映射到像也在纯可极化霍奇结构中分裂，故 $Q$ 的像有一份型指标保持原下界的霍奇提升。去掉扭转后下界为 $b-n$，这证明 (1) 的从左到右。反向由各型的次数直接成立。

例如 $A$ 纯权 $a$，$a+nl$ 偶时取 $b=(a+nl)/2$。只要 $l>0$，就有 $b>a/2$，故第一行消失。逐对剥去后，奇数个变动位置没有霍奇类，偶数个位置的霍奇类全由各份投影配对及 $A$ 自身的霍奇类生成。下一份将逐对去掉投影。
