# 一个端点可动后，普通群只可能还剩正交分块

沿 [255](./sum-pencil-path.md)–[256](./sum-pencil-endshift.md)。本页只作线性代数。$G$ 是复向量空间 $H$ 上保非退化交型 $B$ 的不可约代数群，李代数为 $\mathfrak g$，不预设连通。对 $u,v$ 令
$$
         [u,v]_B z=B(u,z)v-\epsilon B(v,z)u,\qquad
         B(v,u)=\epsilon B(u,v).
$$
$\epsilon=1$ 时是外积，$-1$ 时是对称积。假设有独立向量 $x,y$，满足 $B(x,x)=B(x,y)=0$、$[x,y]_B\in\mathfrak g$，并有 $g\in G$ 使 $gx=x,\ B(y,gy)\ne0$。

**结论。** 存在 $G$ 传递置换的一批两两正交非退化分块 $H_\alpha$，在每块内有全辛或全特殊正交李代数，并且
$$
              H=\bigoplus H_\alpha,\qquad
              \mathfrak g=\bigoplus_\alpha
                              \operatorname{Lie}(\operatorname{Isom}H_\alpha).
$$
$x,y$ 属于同一块。对称型下，第二份假设可换成 $B(y,y)\ne0$，即取 $g=1$。

## 一　不正交的两枚首向量必在同一份连通张成中

取 $W_x=\operatorname{span}G^\circ x$。它受 $\mathfrak g$ 保持。对任意 $a\in Gx$ 同样定义 $W_a$。以下证
$$
         a\in Gx,\quad B(x,a)\ne0
                     \quad\Longrightarrow\quad
          W_a=W_x,\quad [x,a]_B\in\mathfrak g .
\tag{1}
$$

若为交替型，$[x,y]_B$ 及 $[x,gy]_B$ 的李括号给 $[x,x]_B$ 的非零倍。故 $\mathfrak g$ 含 $[a,a]_B$。它施于 $x$ 得 $a$ 的非零倍，反向同理。再取括号得 $[x,a]_B$，即 (1)。

若为对称型，可先在 $y,gy$ 的张成内改选非迷向 $v$，且 $[x,v]_B\in\mathfrak g$。理由是限制型有非零混合项。于 $a$ 同样有非迷向 $w$，$[a,w]_B\in\mathfrak g$。以下简写外积 $\wedge$。缩放 $a$ 令 $B(x,a)=1$，改变 $v$ 一枚 $x$ 的倍数、$w$ 一枚 $a$ 的倍数，使 $v,w$ 同时垂直于 $x,a$。二者的非零自交及已有李代数元不变。

对 $T$ 为任一保型李代数元，有
$$
            [T,u\wedge v]=(Tu)\wedge v+u\wedge(Tv).
$$
依次将 $x\wedge v$ 与 $a\wedge w$ 取一次、二次括号，得到
$$
                  v\wedge w+B(v,w)x\wedge a,\qquad
             -B(v,v)x\wedge w+2B(v,w)x\wedge v .
$$
所以 $x\wedge w\in\mathfrak g$。与 $a\wedge w$ 取括号给 $B(w,w)x\wedge a$。而 $a\wedge w$ 连续两次施于 $x$ 得 $-B(w,w)a$，反向用 $x\wedge w$ 同理，得 (1)。

## 二　不同部分必垂直

若 $W_a,W_b$ 不垂直，存在 $a',b'$ 在各自的 $G^\circ$ 轨道且不垂直。按 (1) 经 $G$ 共轭即知两份相同。全部 $W_a$ 的和是 $H$，因 $G$ 不可约。故不同项两两垂直且各自非退化，只剩有限项，给出所称分块。

固定一块。该块中一枚 $G^\circ$ 轨道张满整块，且轨道不可约。因该块非退化，轨道中不垂直的有序对在全部对中稠密。由 (1) 及线性性，块中任意两个向量的 $[u,v]_B$ 都在 $\mathfrak g$。这些元素各在其它块为零，且张满本块保型李代数。反向 $\mathfrak g$ 保持各块，即得直和等式。

最后 $x\in W_x$，在其中取一枚 $z$ 使 $B(x,z)\ne0$。由 $[x,y]_B z\in W_x$，得 $y$ 亦在该块，证明完毕。
