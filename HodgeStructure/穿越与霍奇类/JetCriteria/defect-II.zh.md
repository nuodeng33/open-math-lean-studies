# 二　从一张二盖的分量商到一步真实除法

沿用[第一份](./defect-I.zh.md)的两分量模型和同一个很一般闭点。令
$$
 \mathcal D^m=\frac{\operatorname{im}\mathcal R_X
           \cap (A^m(Y)\oplus A^m(\widetilde Y))}
          {\mathcal R_X(A^{m-2}(Y)\oplus A^{m-2}(\widetilde Y))}.
$$
主册第 1680 页给出这就是泛纤维 $F$ 在 $t=0$ 处的内禀商。下面的几何计算也可直接用选定模型执行。

## 一　中次及以下

$m\le d$ 时 $\mathcal D^m=0$。事实上 (3) 中 $c\in H^{m-4}(R)$ 来自 $Y$，因为 $m-4< d-2=\dim R$，这是沿两刀逐次弱 Lefschetz。写 $c=a^*c_0$，则
$$
               w=i^*u,\qquad u=x-z-2L c_0 .
$$
若输出代数，$b^*w=a^*u$ 代数。由第一份第三节的加强，把 $u$ 换为代数类而不改变 $a^*u$。但 $m-2\le d-2$，弱 Lefschetz 给 $a^*$ 在该次单射，故 $u$ 本来就代数。用源 $(u,0)$ 重取即可。

## 二　高次逐项单射

取 $m=d+k$，$1\le k\le d$。令
$$
 C^m=\ker\big(L:A^m(Y)\longrightarrow A^{m+2}(Y)\big).
$$
有自然单射
$$
 \frac{C^m}{C^m\cap L A^{m-2}(Y)}
        \hookrightarrow \mathcal D^m,
             \qquad y\longmapsto [(-y,\pi^*y)].                      \tag{1}
$$
上标仍指上同调次数。

给 $y\in C^m$。硬 Lefschetz 给有理上同调 $u\in H^{m-2}(Y)$ 使 $Lu=y$，因为 $L^k$ 满。则 $L^2u=0$。又
$$
                              a^*u=0 .                               \tag{2}
$$
任一互补次测试都在 $H^{d-k-2}(R)$，低于 $R$ 的中次，故来自 $Y$ 上的 $v$。配对就是
$\int_Y 2L^2u\,v=0$；测试次数为负时原目标已为零。由分量公式 $\mathcal R_X(u,0)=(-y,\pi^*y)$。这既证明进入分子，也说明 $u$ 可取代数时输出属于分母。

反过来，若 $(-y,\pi^*y)$ 有代数来源，第一份 (3) 读第一分量即有
$$
           y=L(x-z)-a_*c,\qquad x,z\in A^{m-2}(Y),\quad c\in A^{m-4}(R).
$$
由第一份 (4) 有 $a_*c=2L^2 c'$，其中 $c'\in A^{m-4}(Y)$。于是
$$
                              y=L(x-z-2Lc').                         \tag{3}
$$
这就证明 (1) 单射。这里没有把所有 $R$ 上的代数类都当成 $Y$ 限制。只用推前在很一般闭点的结论。主册另将高次 (1) 推至满射，以下反推只需单射。

## 三　受限测试族

因此对固定的 $(Y,L)$，只要这份 $F$ 的高次分量商都消失，就有

$$
                 y\in A^{d+k}(Y),\quad Ly=0,\quad k>0
       \ \Longrightarrow\
                  y=L\beta,\qquad \beta\in A^{d+k-2}(Y).             \tag{4}
$$
不必对全部分量交矩阵作额外假设。只检验 (1) 内指定两项也足够。只要能在任一有限分歧扩张的一处上方验证这些指定元素消失，由主册第 1681 页对选定点的分裂单射，仍得 (4)。

对维数一的 $Y$ 直接用点类和 $L$ 的次数得 (4)，维数零无非零输入。特别，下面的归纳不会引用不存在的两个高维截面。
