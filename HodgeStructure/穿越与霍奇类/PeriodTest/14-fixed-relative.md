# 一般光滑射影簇上，从仿射截面族的固定相对类取回原簇支撑

设 $X$ 是任一光滑连通复射影簇，$M=\dim X=2n\ge2$，$L$ 很丰沛，$F\in H^0(X,L)$ 的除子光滑。取向量子空间 $A\subset H^0(X,L)$，记 $Y_H=V(F+H)$，$U\subset A$ 是光滑参数开集。设有真闭集 $W\subset X$，满足

* $A$ 中一切截面在 $W$ 各点的一阶喷射为零。
* 在 $X\setminus W$ 上，$A$ 可给一点任意二阶喷射、任意两不同点独立的一阶喷射。

例如 $L=\mathcal O_X(d)$，取一批 $\gamma$ 次方程生成的齐次理想 $J$，令 $W=V(J)$，$A=(J^2)_d$，$d\ge2\gamma+3$ 即可。

**手证结论。** 对
$$
    e\in H^M(X,Y_0;\mathbb C),\qquad e\longmapsto
                  \lambda\in H^M(X,\mathbb Q),
$$
若 $e$ 在 $U$ 上单值不变，则
$$
                        \lambda|_{X\setminus W}=0.                    \tag{1}
$$
若 $\lambda$ 是霍奇类且 $\dim W\le n+1$，则原来的 $\lambda$ 有理代数。这里没有假设 $X$ 是某个超曲面或低维霍奇问题成立，也不需要先把 $\lambda$ 表示为另一个类的消失投影。和只在一张曲线上得到某个边界支撑不同，(1) 给出的是方向系统的预定基点集支撑。

## 1　把相对不变性变成光滑总空间上的零限制

记 $\mathcal Y=\{(x,H):(F+H)(x)=0\}\subset X\times A$，$q$ 为到 $X$ 的投影。对 $U$ 上的相对 Leray 谱序列，弱 Lefschetz 使低于 $M$ 次的相对群为零。因此全局单值不变的 $e$ 来自 $H^M(X\times U,\mathcal Y_U;\mathbb C)$。忘去相对条件得到一个类
$$
     \alpha=p_X^*\lambda+\sum_{j\ge1}\epsilon_j,\qquad
                       \epsilon_j\in H^{M-j}(X)\otimes H^j(U).
$$
因 $\alpha$ 在 $\mathcal Y_U$ 上为零，推回 $X\times U$ 得 $\alpha\,p_X^*c_1(L)=0$。这里族的参数是仿射的，方程本身是 $p_X^*L$ 的截面。硬 Lefschetz 使每个 $j>0$ 时乘 $c_1(L)$ 在 $H^{M-j}(X)$ 上单射，于是全部 $\epsilon_j=0$。所以
$$
                             q^*\lambda|_{\mathcal Y_U}=0.          \tag{2}
$$

## 2　不能直接略过判别式

设 $X^\circ=X\setminus W$。$\mathcal Y|_{X^\circ}$ 为 $X^\circ$ 上的仿射空间丛。删去其中 $(F+H)$ 在 $x$ 点为奇异的子集，记余下为 $T$，维数为 $t=M+\dim A-1$。被删子集在丛中复余维 $M$，由一阶喷射满射得到。因此
$$
                  H^M(X^\circ)\longrightarrow H^M(T)
                          \quad\text{单射},                         \tag{3}
$$
因为有支撑上同调从次数 $2M$ 才开始。记 $D=T\setminus T_U$。在 $T$ 中标记同一成员的另一处奇点
$$
 R=\{(x,H,z)\in T\times X:j_z^1(F+H)=0\},\qquad p:R\to D .
$$
$z$ 自动不属于 $W$，亦不等于 $x$。$p$ 适当满射，因为奇点标记在完整的射影 $X$ 内取。$R$ 是 $T\times X$ 上拉自 $J^1L$ 的秩 $M+1$ 丛的一份正则截面的零点。确实两点一阶喷射独立，保持 $x$ 处函数值为零时，仍能任意调节 $z$ 处一阶喷射。于是 $R$ 光滑，$\dim R=t-1$。

暂不删去 $x$ 奇异的条件，但仍限定 $x\ne z$ 且二者都在 $X^\circ$，得到 $(X^\circ\times X^\circ)\setminus\Delta_X$ 上的仿射丛。恢复 $x$ 非奇异的条件只删去余维 $M$。所以
$$
 H^{M-2}(R)\cong H^{M-2}((X^\circ\times X^\circ)\setminus\Delta_X).
$$
右侧的最低权 $M-2$ 部分来自 $H^{M-2}(X\times X)$，由 [Deligne 的开簇最低权描述和严格性](https://www.numdam.org/item/PMIHES_1971__40__5_0/) 得出。因而对任何最低权 $\xi\in H^{M-2}(R)$，沿 $R\hookrightarrow T\times X\to T$ 的推前为零。事实上，$\xi$ 来自 $X\times X$ 上一份类 $\zeta$，故推前为
$$
          \operatorname{pr}_{T*}\left((q,\mathrm{id}_X)^*\zeta
                       \cdot \operatorname{pr}_X^* c_{M+1}(J^1L)\right)=0 .
$$
最后等号因为 $X$ 只有 $M$ 维。这里要保留完整的 $X$ 作为奇点参数，否则最后的推前可能不是适当的。

## 3　为什么只算最低权就够

设 $a=2t-M$。对任意适当满射 $R\to D$，在 Borel–Moore 同调上
$$
       \operatorname{Gr}_{-a}^W H^{BM}_a(R)\longrightarrow
                         \operatorname{Gr}_{-a}^W H^{BM}_a(D)
                       \quad\text{满射}.                           \tag{4}
$$
给出一个不要求 $p$ 是解消的证明。对偶后只需紧支撑上同调的最高权 $\operatorname{Gr}_a^W H_c^a(D)\to\operatorname{Gr}_a^W H_c^a(R)$ 单射。对 $\dim D$ 归纳，在稠密开集 $D^0$ 上取有限 étale 多截面，允许每个不可约分量分别取。它的存在由通纤维中取一闭点、取闭包并在特征零缩小开集得到。故在 $D^0$ 上拉回单射，因有限 étale 迹在有理系数下可除以次数。若全局原像拉回为零，限制到较小的闭补后由归纳为零，故它来自 $H_c^a(D^0)$ 的最高权。此提升拉到 $R^0$ 上，推入 $H_c^a(R)$ 时仍为零。但这一步在最高权上单射，因为核来自 $H_c^{a-1}(R\setminus R^0)$，权至多 $a-1$。用 $D^0$ 上的单射得证。所有步骤都用与适当拉回相容的开闭长正合列和权严格性。

把 $H_D^M(T)$ 由对偶改写为 $H^{BM}_a(D)(-t)$。到 $H^M(T)$ 的映射若要给出纯重 $M$ 的类，权严格性保证可取一份权 $M$ 的原像，扭转前正是 (4) 的最低权。由 (4) 可再从 $R$ 取原像。因 $\dim R=t-1$，它对应第 2 节的最低权 $\xi\in H^{M-2}(R)$，上节已算得推前为零。所以
$$
        W_M H^M(T)\ \cap\ \ker\{H^M(T)\to H^M(T_U)\}=0 .             \tag{5}
$$
$q^*\lambda$ 来自光滑射影 $X$，恰在所需权上。用 (2)、(5) 与 (3)，得到 (1)。即使 $e$ 是复提升，最后的零限制仍是有理类的零限制。

## 4　从规定轨迹到全部相对不变性

若还给定在原点 $e\in F^n$，且其平坦移动在整个小仿射族里始终落在 $F^n$，则解析延拓确保单值轨道仍在 $F^n$。给定的喷射条件使判别式一般点只有一个普通双点，证明与仿射族的绝对版本相同。每个绕一般点的小圈在相对上同调上的差像至多是一维有理直线。事实上球外相对对 $(X,Y_H^{\rm out})$ 局部平凡，差像来自局部 Milnor 纤维相对边界的 $H^{M-1}$，单节点时维数一。它落在
$$
        V=\operatorname{coker}\{H^{M-1}(X)\longrightarrow H^{M-1}(Y_0)\}
$$
这份纯重 $2n-1$ 的实结构中。任何有理直线的复化都与 $F^n V$ 零交，故每条小圈固定该复提升。小圈及其共轭生成，得到所需的单值不变性。该局部论证与原仓库对指定铅笔的第 356 份一致。

最后，(1) 使 $\lambda$ 位于 $W$ 的同调推前像。按最低权和纯霍奇结构分裂，在射影解消上取霍奇原像。若 $\dim W\le n+1$，原像至多需要除子类，故给出原簇上真正的有理代数循环。没有为每份原类证明存在这样的相对提升。
