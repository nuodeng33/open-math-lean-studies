# 去掉零系数三　原始部分完整留在光滑仿射的全非零开部

沿前两份，写 $C:eH^q(V)\simeq eH^{2a}(U)$ 和 $L:H^{2p}(S)\simeq eH^{2a}(U)$（暂略扭转）。对 $0<p<d$，$q=2(N-d+p-1)$，有精确等式
$$
 \begin{aligned}
  L^{-1} C\,\ker\!\left(eH^q(V)\to eH^q(V^\circ)\right)
                                       &= h H^{2p-2}(S),\\
     e\,W_q H^q(V^\circ)&\simeq
       \left(H^{2p}(S)/hH^{2p-2}(S)\right)(-(N-d-1)).
 \end{aligned}                                                       \tag{1}
$$
下式为有理霍奇结构同构。$V^\circ$ 的显式光滑仿射模型见下一份。

## 一　全部边界只需逐枚推前

令 $F_j=\{c_j=0\}\subset V$，$F=\bigcup_j F_j$，$\dim_\mathbf C V=n=2N-2$。对任意闭代数子集 $Z\subset V$，
$$
             H_Z^b(V)=H_{2n-b}^{\mathrm{BM}}(Z)(-n)
                   \quad\text{权均}\ \ge b .
$$
确实紧支上同调 $H_c^{2n-b}(Z)$ 权至多 $2n-b$，取对偶和相应 Tate 扭转即可。这个结论允许 $Z$ 奇异。

两个闭集 $A,B$ 的带支撑 Mayer–Vietoris 正合列给
$$
      H_A^q(V)\oplus H_B^q(V)\longrightarrow
      H_{A\cup B}^q(V)\longrightarrow H^{q+1}_{A\cap B}(V).
$$
最后一项的 $W_q$ 为零，前两项取 $W_q$ 后第一箭头仍满。归纳得到
$$
                  \bigoplus_j W_q H^q_{F_j}(V)\twoheadrightarrow
                                             W_q H^q_F(V).
$$
在闭开正合列中取 $eW_q$，因 $eH^q(V)$ 按前两份为纯重 $q$，且 $W_qH^{q+1}_F(V)=0$，故 $eH^q(V)$ 从上面各个支撑的总像正是限制核，且余商是 $eW_q H^q(V^\circ)$。这里用到的是混合霍奇结构态射的严格性。

每一 $F_j$ 光滑，Gysin 给 $H^q_{F_j}(V)=H^{q-2}(F_j)(-1)$。按第一份及第二份，$C$ 将这一箭头在相应的全反号部分送到
$$
       \beta\longmapsto k^*(L_I(\beta)\boxtimes \eta_j)=L(-2h\beta).
$$
每一份都给同一个子空间，得 (1)。在本段中逐位置的 $L$ 扭转为 $-(N-d)$，$C$ 将源先扭 $-1$；故沿 $L$ 再逆用 $C$ 后总扭转为 $-(N-d-1)$。

## 二　实际像也逐项相合

写 $A^p(S)$ 为有理代数循环的上同调像。则 (1) 之下实际的代数像为
$$
         \big(A^p(S)+hH^{2p-2}(S)\big)/hH^{2p-2}(S).               \tag{2}
$$
从右到左用两边的实际推拉及开限制。反向给一枚开部上的实际循环，先在光滑 $V$ 中取各分量闭包并施 $e$。其在 $V$ 上的类已经是实际类，按同一 $C$、$L^{-1}$ 用主册 1776–1779 的操作取回即可。因而不必让任一开部循环本身延拓为某个指定闭包。这里在有理系数取投影，不主张整格无损。

若 $2p\le d$，硬 Lefschetz 给
$$
           H^{2p}(S)=P^{2p}(S)\oplus h H^{2p-2}(S).
$$
故原始空间在 $V^\circ$ 上完整保留，也给尽全反号最低权。取回一枚具体原始类 $\alpha$ 时，若其开部像代数，则已经得到 $S$ 上一枚实际类 $z$，满足
$$
                        \alpha-z=h\beta
$$
且 $\beta$ 为有理霍奇类。因为乘 $h$ 在该处单射并按型别升一档。若低一余维的霍奇类都代数，则已取得原 $\alpha$，不需要假设代数的本原投影存在。若 $d=2p$，不预设低次情形也有 $\int_S\alpha z=\int_S\alpha^2$，非零原始霍奇类的这一配对必非零。

因此若对所有本构造的 $V^\circ$ 在 $0<2p\le d$ 所列的 (1) 部分能逐个实现全部有理霍奇类，则对每张原簇可按余维从零起归纳，借 (2) 达到整个下半部，再用硬 Lefschetz 乘回上半部。反向若一般有理霍奇猜想成立，用纯极化结构的半单性或 Lefschetz 分解，从下半部的商取霍奇原像再施实际推拉即可。这个判据仍缺少在开部中主动找到代数代表的机制。
