# 只验两次扭转，整层的完美类全部来自环境

以下给第 117–119 页的加强和更短证明。仅借用主线第 1319 页的线性矩阵代数和 [Kapranov 的旋量分解与确切序列，见 Kuznetsov (4.1)、(4.2)](https://api.algebraicgeometry.nl/Article/21108/2025-4-015.pdf#page=20)。第 117 页的幂等元法仍能直接计算两个系数。第 119 页的额外正扭条件只用于延拓丛本身。

令 $B$ 光滑复拟射影，$Q=Q^4$，$D=Q^3$ 为光滑超平面，$S$ 为 $D$ 的负旋量丛，$\pi$ 表示向 $B$ 投影。给 $B\times mD$ 上任意秩实际丛 $F$，记 $F_j=F|_{jD}$，这里下标一表示约化。只假设
$$
                  R\pi_*F_1(-1)=R\pi_*F_1(-2)=0.                   \tag{1}
$$
**工作结论，手证待独审。** 若 $m\ge3$，则
$$
             [F]\in\operatorname{im}\big(K_0(B\times Q)
                                       \longrightarrow K_0(B\times mD)\big).
                                                                    \tag{2}
$$
若 $m=2$ 且 $B$ 射影，则普通微分项由底的复数倍代数方向给出。两层结论也包括 (1) 成立但纤维不是 ACM 的例子。全程不假定任何一个从直像取出的系数层在底上秩不跳。

## 1　约化层上的五项

由第 117 页三角 (3)，记其底复形为 $P,M$。对 $i\notin\{-1,0\}$，
$$
                 \mathcal H^i(M)\boxtimes S
                    \simeq \mathcal H^{i+1}(P)\boxtimes\mathcal O .
$$
沿辅助因子推到 $B$，$R\Gamma(S)=0$，故右边的系数层必零，左边也为零。取剩余各层得
$$
 0\to K\boxtimes S\to A\boxtimes\mathcal O
       \xrightarrow{\rm ev} F_1\to V\boxtimes S\to C\boxtimes\mathcal O\to0,
                                                                    \tag{3}
$$
其中 $A=\pi_*F_1$，其余三份 $K,V,C$ 均为 $B$ 上相干层。中间箭头来自评价。**不要求**其中任何一个直像在换到特殊点后仍计算其纤维的相应上同调。

令 $H_1=\operatorname{coker}(\mathrm{ev})$。有
$$
    0\to H_1\to V\boxtimes S\to C\boxtimes\mathcal O\to0,\qquad
             R\pi_* H_1=C[-1].
                                                                    \tag{4}
$$
$S$ 在全部扭数无一次和二次上同调。例如由式 (2) 的旋量列及 $R\Gamma(S),R\Gamma(S(-1)),R\Gamma(S(-2))$ 全零，沿扭转逐次递推。负扭时零次也无。由 (4)，对每个 $j\ge1$，
$$
             R^i\pi_* H_1(-j)=0\quad(0\le i\le2).
$$
再把 (3) 从评价像截成两条短正合列，得到
$$
              R^i\pi_* F_1(-j)=0\quad(0\le i\le1,\ j\ge1).
$$
因而每层 $\pi_*F_j\to\pi_*F_1=A$ 都是同构。

## 2　令评价映射的核和余核同时提升

各层有评价 $\mathrm{ev}_j:A\boxtimes\mathcal O_{jD}\to F_j$。记核为 $K_j$，余核为 $H_j$。已知 $K_1=K\boxtimes S$。以下证明
$$
  0\to K_1(-j)\to K_{j+1}\to K_j\to0,\qquad
  0\to H_1(-j)\to H_{j+1}\to H_j\to0                               \tag{5}
$$
均为自然幂次过滤，且 $K_j,H_j$ 到第 1 层的普通限制分别为 $K_1,H_1$。

将 $\mathrm{ev}_{j+1}$ 放到源、靶的第 $j+1$ 层到第 $j$ 层短正合列之间，核上的映射正是 $\mathrm{ev}_1(-j)$。蛇引理中惟一需要消去的箭头为
$$
                            K_j\longrightarrow H_1(-j).
$$
归纳知它经 $K_1$ 分解，因为目标被 $t$ 杀掉。可是 $H_1\subset V\boxtimes S$，且
$\operatorname{Hom}_D(S,S(-j))=0$ 对 $j>0$。所以该箭头为零。系数层即使不局部自由，外积之间的零次 Hom 也由底的 Hom 和辅助因子的零次 Hom 相乘，可由导出 Künneth 或底上的局部自由消解看出。

这给 (5)。为核对归纳中的限制断言，余核因右正合自动成立。对核，按 (5) 到每一较低层已满射。沿局部标架，将一枚落在 $K_{j+1}$ 的元素模 $t$。若模 $t$ 为零，其在 $K_j$ 的像由归纳可写作 $t$ 倍。将这个乘子提升到 $K_{j+1}$ 后扣掉 $t$ 倍，余下在 $K_1(-j)$。而最后这份恰是 $t^j$ 乘 $K_{j+1}$ 的像，因为 $K_{j+1}\to K_1$ 满射，且在源的标准过滤中乘 $t^j$ 只读模 $t$ 项。故核模 $t$ 确为 $K_1$。逐层重复，也得到每一级幂次子商由模一元素乘相应 $t$ 次幂得到。这证明 (5) 是实际幂次过滤。

## 3　将余核补成第二份纯旋量系数

由 (4)、(5) 及第 1 节的消失，$\pi_*H_m=0$，$R^1\pi_*H_m\xrightarrow{\sim} C$。于是
$$
   \operatorname{Ext}^1_{B\times mD}(C\boxtimes\mathcal O_{mD},H_m)
       \simeq \operatorname{Hom}_B(C,C).
$$
这是平坦拉回与导出推前的伴随，以及 $R\pi_*H_m$ 从一次起的截断。取恒等给出的扩张
$$
            0\to H_m\to V_m\to C\boxtimes\mathcal O_{mD}\to0 .
                                                                    \tag{6}
$$
限制到 $D$ 仍正合，因为末项相对于 $mD$ 平坦。其类与 (4) 是同一份，在 $(4)$ 中连接到 $R^1\pi_* H_1$ 的映射就是恒等确定的识别。故 $V_m|_D=V\boxtimes S$。又 (4) 与 (5) 逐层给出 $V_m$ 的第 $j$ 级幂次子商为 $(V\boxtimes S)(-j)$。具体可先对 (6) 取 $t^j$ 子层，因末项在辅助方向平坦，得短正合列；再取相邻商，左、右两项均由约化层乘 $t^j$ 得同构，故中间项亦然。

## 4　整类公式

按主线第 1317 页取有限平坦二重投影 $\rho:mD\to m\mathbf P^3\subset\mathbf P^4$。有 $\rho_* S=\mathcal O(-1)^4$。例如它无中间上同调，按 Horrocks 分裂，且零次及三次在适当负扭下的消失使各次数恰为 $-1$。细说，$H^0(S)=0$ 使次数 $\le-1$，$H^3(S(-2))=0$ 使次数 $\ge-1$。

对 $J_m=K_m$ 或 $V_m$，记 $W=K$ 或 $V$，则在整层上
$$
                           \rho_* J_m\simeq W^4\boxtimes\mathcal O(-1).
$$
将左侧扭一次，它的约化层为 $W^4\boxtimes\mathcal O$，各更高分次为 $W^4\boxtimes\mathcal O(-j)$。负扭线丛的零、一次消失表明零次直像正是 $W^4$。评价映射在约化层为同构，在每个分次亦然，由过滤即得所述式。

因此 $J_m$ 是主线第 1319 页的单次数情形。$m\ge3$ 时，比较二次系数就使全部 Clifford 关系在整个射影空间上成立，所得表示按两份旋量丛分裂，给出来自 $B\times Q$ 的完美类。此处只需 $B$ 光滑，未用射影性。$m=2$ 时若底射影，按同一页常系数多项式分解，得到底相干层与标量变形旋量丛的有限过滤。两种情形下 $K_m,V_m$ 都在奇异厚层上完美。由 (5)、(6) 和评价的核、余核，所有中间项也都是完美对象，于是
$$
                     [F]=[A\boxtimes\mathcal O]+[V_m]
                                  -[K_m]-[C\boxtimes\mathcal O]
                       \quad\text{于 }K_0(B\times mD).               \tag{7}
$$
已证 (2)，也得到二层读数的复代数张成结论。

特别对第 112 页开部模型，只在 $A$ 上方要求两次扭转无上同调，由上半连续性可缩小到一个仍含 $A$ 的开部上满足 (1)。于是**第四层**即能取回原簇循环，无需第 119 页的正一次扭转检验。对主线第 1320 页的全局模型，只用**第二层**及两次扭转，已足以将贝蒂有理目标取回。
