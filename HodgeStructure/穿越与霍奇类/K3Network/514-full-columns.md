# 秩一剪切的卷积矩阵。从原表传递到整个无迹李代数的线性论证

本页配套 OrbitCo 的几何输入说明，沿 [502](./502-third-character.md) 的余圈约定。原来的四维空间可换成任意非零有限维空间 $V$，底域为任意特征零域。给有序 $n$ 份线性算子 $R_i$，从 $i=0$ 计至 $n-1$。设
$$
          (1+R_{n-1})\cdots(1+R_0)=bI
$$
且 $1+R_i$ 无公共非零真不变子空间。取 $a\ne0,1$ 且 $ab\ne1$。用 $R_i=B_i-I,\ a=\lambda$ 即为 502、508 的输入。在
$$
           W=\bigoplus_i\operatorname{im}(R_i)
$$
取矩阵 $T_i(w)=w+D_i(w_i)$，其中
$$
       D_i(y)_j=R_j
        \begin{cases}y&i<j,\\ay&i\ge j\end{cases}
                 +\mathbf 1_{i=j}(a-1)y .                           \tag{1}
$$

## 一　任意秩下已经不可约

实质上，连一枚满秩 $R_i$ 或各 $R_i$ 秩一的假设都可不用。先在 $V^n$ 证明 $D:y\mapsto\sum D_i(y_i)$ 双射。核向量令
$$
              u_j=\sum_{i<j}y_i+a\sum_{i\ge j}y_i .
$$
则 $u_{j+1}=(1+R_j)u_j$，而 $u_0=a u_n$，故 $ab\ne1$ 迫全部 $u_j$ 为零，全部 $y_i$ 为零。满射由有限维。若 $D y\in W$，则第 $j$ 行 $R_j u_j+(a-1)y_j$ 强制 $y\in W$。

若 $U\subset W$ 受所有 $T_i$ 保持，置
$$
             P=\{v\in V:\ D_j(R_j v)\in U\quad\forall j\}.
$$
只要 $D_i(v)\in U$ 就有 $v\in P$。确实各用一次 $T_j-I$，当 $j=i$ 时再减去 $(a-1)D_i(v)$ 并除 $a$；其它行由 (1) 直接得到。故 $P$ 受每个 $R_i$ 保持。$P=0$ 时用 $T_i-I$ 提取 $w\in U$ 的每个坐标得 $U=0$。$P=V$ 时因 $D$ 在 $W$ 上满，得 $U=W$。

## 二　无须预先给单位分支不可约

设 $R_i=v_i\otimes q_i$，$v_i,q_i$ 均非零，且 $q_i(v_i)=0$。将 $W$ 用 $w_i=x_i v_i$ 识别为 $K^n$。$p_i$ 为第 $i$ 枚取值行，$e_i=D_i(v_i)/(a-1)$ 按此坐标写，则 $p_i(e_i)=1$ 且
$$
                      T_i=1+(a-1)e_i\otimes p_i .
$$
今后再设 $a\ne a^{-1}$。令 $\mathfrak l\subset\operatorname{End}(W)$ 为任一对括号封闭、并由各 $T_i,T_i^{-1}$ 共轭保留的线性空间。若其中存在非标量，则
$$
                             \mathfrak{sl}(W)\subseteq\mathfrak l .     \tag{2}
$$
这里甚至无需 $\mathfrak l$ 约化或可代数化。

先固定一行，省略下标，令 $P=e\otimes p$。两种共轭相减除以 $a-a^{-1}$ 即得任一 $A\in\mathfrak l$ 的 $[P,A]$ 仍在 $\mathfrak l$。再用一次并取半和、半差，得到
$$
      (Ae-p(Ae)e)\otimes p,\qquad
                     e\otimes(pA-p(Ae)p) \in\mathfrak l .             \tag{3}
$$
每份平方为零，故在任意共同权空间上均为零。由此 $[P,A]$ 也消去该权空间，故 $P$ 保持它。对各行皆然。由第一节，若有一枚非零共同权向量，其权空间即全体，与非标量条件矛盾。

在任一非零 $\mathfrak l$ 不变空间中取非零的最小不变空间 $U$。若 $e\notin U$，则 $U\cap\ker p$ 仍然不变，因 $[P,A]$ 作用于 $x\in U\cap\ker p$ 给 $p(Ax)e\in U$，故 $p(Ax)=0$。这个交若为零，则 $U$ 是一条共同权线，已排除。故 $U\subset\ker p$。所以每一行或有 $e_i\in U$，或有 $U\subset\ker p_i$。于是 $U$ 受全部 $T_i$ 保持，得 $U=W$。这证明了 $\mathfrak l$ 自身作用不可约。

## 三　填全每一枚秩一项的无迹修正

继续一行 $(e,p)$。令 $C$ 为全部使 $(x-p(x)e)\otimes p\in\mathfrak l$ 的向量 $x$。它包含 $e$ 和一切 $Ae$。给 $x\in C$ 及 $D=(x-p(x)e)\otimes p$，则
$$
                Ax=[A,D]e+p(Ae)(x-p(x)e)+p(x)Ae\in C .
$$
故 $C=W$。对另一侧，若 $x$ 被 $p$ 及全部 $pA$ 消去，则它们的共同核是 $\mathfrak l$ 不变空间。确实对任意 $B\in\mathfrak l$ 取 $E=e\otimes(pB-p(Be)p)$，则
$$
                   0=p([E,A]x)=p(BAx).
$$
故此共同核为零，$p,pA$ 张满对偶。由 (3)，对任意 $q$ 都有 $e\otimes(q-q(e)p)\in\mathfrak l$。

将两向的两个算子作括号，再加 $q(e)$ 倍前者及 $p(x)$ 倍后者，得到
$$
                   x\otimes q-q(x)e\otimes p\in\mathfrak l .
$$
对任一无迹算子作基列展开，修正项之和恰消，证得 (2)。

这给出 508 的替代线性证明。所用几何群的行列式有限，且其 Zariski 闭包无限，故在复数上李代数非零而全无迹，当然含有非标量。单值来源、余圈公式、由极化得无限及最后从李代数到连通代数群仍用手证。形式部分另列核验范围。
