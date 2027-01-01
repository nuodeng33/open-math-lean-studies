# 尖点整核（八）任意互素双生成元的局部环、完备环与整零核

**工作手证，待复核。** 沿主册 W1410–1411。$k=\overline{\mathbb Q}$，$X/k$ 光滑射影，$n=\dim X$，$q=\lfloor n/2\rfloor$。取互素整数 $2\le a<b$，令 $x=t^a,y=t^b$，
$$
 A_0=k[x,y]/(y^a-x^b)\subset k[t]=B_0,\qquad
 S=a\mathbb N+b\mathbb N,\quad G=\mathbb N\setminus S .
$$
取原点处的局部环或其完备环 $A,B$，极大理想 $\mathfrak m=(x,y)$。令
$$
 V_j=HH_{-2j}(X/k),\quad L_k=\operatorname{span}_k
                \operatorname{ch}_{HH}K_0(X)\subset V_0,\qquad
 D_A=\ker[K_0(X_A)\to K_0(X_B)] .
$$
下标 $[w]$ 记 $t\mapsto c t$ 的拉回按 $c^w$ 作用。两种环给出相同答案，
$$
 \boxed{\displaystyle
 D_A=
    \bigoplus_{g\in G}(V_0/L_k)[g]\ \oplus\
    \bigoplus_{\substack{1\le j\le q\\0\le u\le b-2\\0\le v\le a-2}}
           V_j[(j-1)ab+(u+1)a+(v+1)b].
 }                                                                     \tag{1}
$$

第一项正是向一切 $\mathfrak m$ 进有限层限制为零的部分，且**单独取 $\mathfrak m^{a+b-2}$ 即有同一个核**。若存在任一 $j\ge1$ 使 $V_j\ne0$，这个统一厚度最小。若所有这些项均为零，第一层即够。有限层非消失的要点在 [IX](./cusp-IX.zh.md)，以下先计算各权和边界。

## 一　双生成元的低位与高位

按主册 W1411 的带支撑切除，$K(X_A,X_B)$ 可先在多项式模型上算。确实除原点外正规化为同构，局部化及完备化均平坦，且在所用支撑的每个有限阶邻域上为同构。相对于 $B$ 的理想 $(x,y)B=(t^a)$ 与 $(t)$ 给共尾厚度。保留平凡化的相对群 $\pi_0K(X_A,X_B)$ 因此按 W1399 在 $k$ 上计算
$$
         HC_{-1}\big(HH(X/k)\otimes
                    \operatorname{Fib}(HH(A_0/k)\to HH(B_0/k))\big).
$$
这里 $HH$ 表混合复形。由底环的自由解消 $\partial h=y^a-x^b$，$\deg h=1$，普通 Hochschild 同调可在
$$
   A_0\otimes\bigwedge(dx,dy)\otimes k[r],\qquad
                 |r|=2,\quad \partial r=a y^{a-1}dy-b x^{b-1}dx
$$
计算。给 $r$ 权 $ab$。系数下降在每份外幂上执行，Connes 及 Euler 作用先在自由解消上算。

记 $F=ab-a-b$。相对 Hochschild 同调在次数 $-1,0$ 的基分别是 $t^g$ 和 $t^{g-1}dt$ 的像，$g\in G$。后者因为 $\Omega_{A_0/k}^1$ 在正规化上的像恰为所有权在 $S\setminus0$ 的一形式。每个 $j\ge1$，次数 $2j$ 的基为
$$
                x^u y^v\,dx\wedge dy\,r^{j-1},
             \qquad 0\le u\le b-2,\quad 0\le v\le a-2.              \tag{2}
$$
确实 $r^j$ 项无核，另项商掉偏导理想 $(x^{b-1},y^{a-1})$。次数 $2j-1$ 的相对项为
$$
                  x^u y^v\,(b y\,dx-a x\,dy)\,r^{j-1} .             \tag{3}
$$
在 $j=1$ 这是一次微分拉到正规化的核。$j>1$ 时是与 $\partial r$ 楔积为零的条件。两者在分式域内都给 $c(t)(b y\,dx-a x\,dy)$，要求 $xc,yc\in A_0$，并模去 $c\in t^F A_0$，因为 $x t^F=y^{a-1}$，$y t^F=x^{b-1}$。

具体写 $c$ 为有限 Laurent 多项式，任一指数 $z$ 唯一写成 $i a+j' b$，$0\le i<b$，$j'\in\mathbb Z$。在 $S$ 内等价于 $j'\ge0$。若不在 $S$ 而加 $a$ 或加 $b$ 后都在 $S$，就只能 $j'=-1,i=b-1$，即 $z=F$。故所求商为 $A_0/(x^{b-1},y^{a-1})$，得 (3)。同一计算给 $G$ 的最大元 $F$。

各 (2)–(3) 组成同权的一对，它们与缺口权不交，彼此也不重。确实模 $b$ 和模 $a$ 就恢复 $u,v$，再由等式恢复 $j$。所有非零权上用 Euler 收缩，Connes 从低位到高位为同构。与 W1399 一样，低位链和其真实 Connes 像给自由混合对，张上 $X$ 求 $HC_{-1}$ 后只取低位一份 $V_j$，缺口取 $V_0$。故保留平凡化时所得恰为 (1) 把每一份 $V_0/L_k$ 换成 $V_0$。

## 二　实际环只扣掉每份缺口里的代数张成

先用 IX 的有限层检验。每个 (2) 对应的高权在 $\mathfrak m^{a+b-2}$ 上均可见，缺口权则因为所有参数槽权的和都在 $S$，在每一有限层必零。故正规化的 $K_1(X_B)$ 给相对群的边界只在缺口权。

要同时标定这些权，取 $M>F$，令 $B'=k[t]/t^M$，$A'$ 为 $A_0$ 在其中的像。由 $A\to A'$、$B\to B'$ 形成成对的有限截断。在每个缺口 $g$，$A'$ 的正规化 Hochschild 链该权为零，$B'$ 的该权与 $B_0$ 完全相同。这里正规化链是指 Hochschild 的归一复形，不涉及环的整闭化。因此相对比较在每个缺口权给同构，标定为 $B'$ 端相对 $X$ 的一次 $K$ 群中的权 $g$。按 W1409 即为 $V_0$，读数是沿 $dt$ 的一次项积分后取 $t^g$ 的系数。陈特征及边界的自然性可在 $A_0,B_0$ 与 $A',B'$ 之间核验，不对完备环直接用有限型比较。

由 W1410，一切缺口的同时边界像都在 $\bigoplus_{g\in G}L_k[g]$。反向，即使只在局部环上，也可将 $\exp(\lambda t^g)$ 截至 $M-1$ 次，得常数项一的真实可逆多项式局部元，乘以任一整 $K_0(X)$ 类。它在各缺口中仅留下第 $g$ 处的 $\lambda$ 倍陈特征。故边界像正是上述直和，证明 (1) 及局部与完备两种模型的比较。

特别有 $\#G=(a-1)(b-1)/2$。确实在模 $b$ 的余数 $ia$ 上，$0\le i<b$，缺口个数为 $\lfloor ia/b\rfloor$，求和即可。于是对同一个 $X$，形式盘实际与相容之差的单个系数 $V_0/L_k$，在完备双生成元尖点上恰被复制 $\frac12(a-1)(b-1)$ 份，且每一份都由自己的缩放权单独选出。
