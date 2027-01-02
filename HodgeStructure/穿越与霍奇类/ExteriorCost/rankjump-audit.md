# 有界余维乘法与总平方的首次省维，Lean 入口范围

对应 [401](./rankjump-rank.md) 至 [407](./rankjump-secant.md)。源码在 [RankJump](./RankJump)，用 Lean 4.37.1。分为线性代数和数值计数两个入口。几何输入均为手证，没有在 Lean 内定义代数簇、切空间、霍奇结构或有理霍奇猜想。

## 一　从实际乘法表推导有界余维

[RankJump.bound](./RankJump/RjBound.lean) 在任意域的向量空间 $A,B$、双线性箭头 $z:A\times A\to B$ 上证明乘积的余维界。输入子空间 $p\subset A$ 有限余维至多 $r$，$q\subset B$ 含 $z(p,p)$。对于有限非空有序变量集 $\iota$，字 $i$ 是变量的非负整数指数表，$\operatorname{wt}(i)$ 是指数和。$\sigma$ 为有限标记集。对每个 $e\in\sigma$ 有次数 $k_e,l_e\ge2r$ 及两类向量表 $a_e(i),b_e(j)$，当所用两个字次数分别为 $k_e,l_e$ 时
$$
                       z(a_e(i),b_e(j))=v_e(i+j).
$$
各个次数 $k_e+l_e$ 上的 $v_e$ 合起来张成 $B$，不要求独立。

结论为
$$
                   \dim (B/q)\le|\sigma|(2r+1)^{|\iota|}.
$$
对应 401 页 Noether 正规化后 $\sigma$ 标记有限模生成元 $w_e$，两份表分别为 $t^i,w_e t^j$，其中 $k_e=k,\ l_e=k-\deg w_e$。次数以外的值任选零。具体的正规化和模生成性仍由手证给出。形式化中 [RjPivot](./RankJump/RjPivot.lean) 以商空间的真维数逐步选主元，[RjSplit](./RankJump/RjSplit.lean) 用两位指数产生 $2r+1$ 种分拆且避开两端禁位，[RjBlock](./RankJump/RjBlock.lean) 在字典序最小例外字处利用两个地址同时消去，[RjShell](./RankJump/RjShell.lean) 将边缘字用每位截到 $2r$ 的上界恢复。故常数与手稿中按最大坐标分组的常数稍有出入。

[RankJump.tangent_bound](./RankJump/RjTrace.lean) 给出另一个入口。令 $B$ 有限维，底线性式为 $\beta:B\to K$，方向为 $\gamma:B\to K$。假定子空间 $w\subseteq B^\vee$ 的每个 $\gamma$ 满足 Motion 条件
$$
       \beta(z(A,p))=0,\qquad
       \forall x\in p \quad \exists t\in A \quad
                  \forall y\in A,\quad
                  \gamma(z(x,y))+\beta(z(t,y))=0 .
$$
几何中这是秩恒定处核向量 $x$ 作一阶延拓 $x+\epsilon t$ 的等式，在可逆主块上解线性方程可得，$p$ 取两侧根基。Lean 从此给出 $\dim w$ 的同一上界。这里不要求先给出 $\gamma$ 对 $z(p,p)$ 的消失或任何关于 $\dim w$ 的上界。

## 二　从块容量到临界整数

[RjLoss](./RankJump/RjLoss.lean) 的 Counts 把每个块的列数 $u_i$、实际增加的秩 $v_i$ 作为自然数输入。$z$ 是湮灭空间的向量维数，$m$ 行有 $a$ 枚切平面、$s$ 对满秩图、其余共 other 枚。输入包括 $u_i\le3,v_i\le u_i$、各自总和、容纳维数 dim 的约束。limit 仅在 $z$ 大于 cap 时输入 $22$ 倍缺秩块数至多 $3m$。这是 402 用 $D=24$ 的关联计数，取 $\varepsilon=1/2$。

[RjThreshold](./RankJump/RjThreshold.lean) 的 Faces 给出 404 两节对各型费用的备选不等式。cap 同时放大至覆盖 401–404 用到的全部固定常数，故要求 $N>100\cdot\text{cap}+100$ 及 $N>20d$。令
$$
 s_1=\lfloor(3m-2N+5)/4\rfloor,\quad s_2=\lfloor(m+1)/2\rfloor-d,
 \quad T_0=\min(s_1,s_2)-1 .
$$
Counts.sharp 从这些输入及 $2m<N+\operatorname{dim}+T_0$ 证明
$$
                  N+\operatorname{dim}+\text{other}+s\le 2m .
$$
没有预先要求 $2m-N-\operatorname{dim}$ 非负。余维及门槛在 Lean 中以移项后的自然数式子比较。

[RjEdge](./RankJump/RjEdge.lean) 的 edge 从 $20d<N\le m,\ d\ge2$ 取出 $a,s,\operatorname{dim}$，使 $a+2s=m$、$s=T_0+1$ 且 $\operatorname{dim}+N+s=2m+1$，并证明 406 或 407 所需的线性数量。一般参数处同取开集、横截与割线存在仍在手稿中。

## 三　重放记录

[verify.py](./RankJump/verify.py) 固定九份依赖。在临时目录以零信任、单线程、警告视为错误完成十三个模块的全新编译。35 个定理；检查 82 份声明的公理白名单及 29 条实际证明项路径，再逐模块回放及用 leanchecker 的 --fresh 模式重放汇总入口，均通过。[AUDIT.txt](./RankJump/AUDIT.txt) 的 SHA-256 为 FF578F18ACECF3F6323F441EA7EF7FE03BAD672E786009A43A3BF3864E86FD9D。未在此次重编 mathlib。
