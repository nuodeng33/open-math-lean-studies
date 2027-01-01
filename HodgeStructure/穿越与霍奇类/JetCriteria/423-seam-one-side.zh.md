# 423　当缝上的限制像由另一侧给全，待证一侧完全不用标准猜想

记中央两侧为 $A,B$。$B$ 是已知的一侧。沿 [417](./417-seam-basis.zh.md)–[422](./422-seam-all-degrees.zh.md)。

**单侧传递。** 假设 $B$ 满足 Lefschetz 标准猜想 B，$\Delta(B)$ 代数，且各次有
$$
    \operatorname{im}\big(H^j(A)\longrightarrow H^j(D)\big)
       \ \subset\
    \operatorname{im}\big(H^j(B)\longrightarrow H^j(D)\big).                      \tag{1}
$$
若很一般附近纤维的 $\Delta(F)$ 代数，则 $\Delta(A)$ 代数。对 $A,D,F$ 都不用 Lefschetz 标准猜想，连 $A$ 的中次投影也不预设。

## 一　任意次数上造一份实际补链算子

[421](./421-seam-projector.zh.md) 的分解 $V_j\oplus U_j$ 按 (1) 已可只用 $B$ 一侧定义。因此其第二节中可取 $f_j$ 仅为 $B$ 的限制，仍得 (3) 的全部消失投影。还有一份实际对应
$$
                 R:H^*(A)\longrightarrow H^*(B),\qquad
                 i_B^*R=i_A^*
$$
在全部次数上成立。逐次取
$$
         R_j=(f_{2n-j}^t f_j)^+\, f_{2n-j}^t\, i_A^*,\qquad n=d-1 .
$$
末尾用完整未分次的限制即可，因为广义逆只作用在指定次数。超过 $2n$ 的位置取零。经 Poincaré 对偶把 $R$ 也看成同次数的同调映射，则 $g_BR=g_A$，这里 $g$ 仍指与 $D$ 相交。

## 二　所有中间槽也容许混合次数

把 422 已收走全部缝上位置的代数类记为 $\Psi$，作用在 $(A\sqcup B)^k$ 上。它有以下较强的性质。若
$$
       x_i\in H_{a_i}(A),\quad y_i\in H_{a_i}(B),\qquad
       g_A x_i=g_B y_i,\qquad\sum_i a_i=kd ,
$$
且至少一个 $a_i\ne d$，则
$$
                      \big\langle\Psi,\prod_i(x_i,y_i)\big\rangle=0 .          \tag{2}
$$
事实上 417 的 $C$ 链同样可作，把交链维数改成 $a_i-2$，桥维数改成 $a_i-1$。低于零的链直接取空，零次或一次链可取在开部。418 的内组计数只用一枚 $C$ 的整圆筒贡献两个实方向、桥只有固定半径，故不变。419–422 的方向号也同样成立。始终保持所有 $C$ 位于 $J,T$ 之前，内组 $C$ 的两个实法方向整体经过其余底变量无号；外侧 $C$ 不添纤维变量。故 422 的混合次数论证仍适用。由于 $\alpha$ 在附近纤维严格为逐槽中次，这些读数都为零。

当所有 $a_i=d$ 时，$\Psi$ 在 $I^\perp$ 上的读数恰为经商 $I^\perp\to K$ 拉回的一份非零顶外形式。对任意基的非零性已见 422，尚要核对消掉 $I$。由 417 的中央收缩，$C$ 链给定的 $(x,y)$ 若在 $I$ 中，收缩即为零。收缩的核正由 $T$ 基张成，因为 $C$ 的一组提升和 $J$ 基在中央独立，$T$ 全被杀掉。于是该槽与已经占满 $T$ 的其它槽在附近行列式中给零。同理换提升或取组合只差这些圆转移。$J$ 测试若投影改变一份基关系，其差落在 $C,T$ 所张的空间，行列式也不变。故确实得到所述形式。

## 三　借已知一侧的体积补上丢失的方向

以下全在中次。记
$$
        I_B=i_{B*}H_d(D),\qquad N=\ker g_B=I_B^\perp\subset H_d(B).
$$
$I\to I_B$ 的第二投影同构。确实 (1) 在 $j=d$ 给 $\ker i_{B*}\subset\ker i_{A*}$。$I_B$ 可由 $B$ 的实际次数对应取到，使用 421 最后一段的单侧形式即可。$I_B,N$ 各自的投影可在 $B$ 上按极化取，保留中次、杀掉其它次数。这两者未必按原交型互补，以下不作这个假设。

写 $b_B=b_d(B)$，$\dim I_B=a$，$\dim N=b_B-a$。有满射
$$
 M:H_d(A)\oplus N\longrightarrow K,\qquad
              M(x,y)=[x,Rx+y] .
$$
由 $g_BR=g_A$ 即得，因为任一 $(x,z)\in I^\perp$ 都有 $z-Rx\in N$。核通过第二坐标 $Rx+y$ 同构于 $I_B$。若 $p_B$ 是取到 $I_B$ 的任一上述投影，则
$$
              (M,L):H_d(A)\oplus N\xrightarrow{\ \sim\ }K\oplus I_B,\qquad
              L(x,y)=p_B(Rx+y).                                               \tag{3}
$$

已知的 $\Delta(B)$ 提供一份实际非零 $\det I_B^*\otimes\det N^*$，以及实际非零 $\det N\otimes\det I_B$。具体地，$H_d(B)=I_B\oplus N'$，其中 $N'$ 是按变号极化的正交补。若原交型为 $Q_B$、变号为 $h_B$，则 $N'=h_B N$。故用各槽投影及 $h_B$ 可从 $\Delta(B)$ 的形式和对偶体积都得到所述两份张量。还可由限制到 $N$ 的极化或其逆在 $\det N$ 与 $\det N^*$ 间代数互换。这里用 B 所给的真实对应，不需要 $\det I_B$ 或 $\det N$ 各自代数。

取 $\Psi$ 经 $(x,y)\mapsto(x,Rx+y)$ 拉回，再接 $\det I_B^*$ 经 $L$ 拉回的 $a$ 枚位置，对 $k+a$ 枚输入全交替。把前 $b_d(A)$ 枚限制到 $A$，余下 $b_B-a$ 枚与上述同一份 $\det I_B^*\otimes\det N$ 中的 $\det N$ 因子收掉。这些操作可逐项按普通张量次序作外积、图拉回及收缩，形式地写 $H_d(A)\oplus N$ 只为记账，实际用 $A\sqcup B$ 并在 $B$ 输入预先取 $N$ 投影。按 (3) 及 $\Psi$ 的中次读数，所得在 $A$ 各中次上就是非零体积。

最后，任何 $A$ 的非中次输入若派给 $L$ 都被 $p_B$ 杀掉，若派给 $\Psi$ 则由 (2) 杀掉。改变槽序即使引入奇次的 Koszul 号，也不影响这些逐项的零。由 Künneth 对偶，最终实际类纯在各个 $A$ 的中次，故准确给出 $\Delta(A)$。这就是无需 $A$ 的次数投影之处。
