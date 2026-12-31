# 任意原簇的高次截面循环给出整混合霍奇提升

本页和下一页为手证，尚待独立核查。退化环面、全分支上的模整数特征及杯盘检验直接受 [Sayed Barez 的 Hexagon 预印本，第 3–9 节](https://hexagonmath.org/pdf/2612.07067v1) 启发。该文讨论射影空间内的奇维完全交，使用 Abel–Jacobi 像的挠性。下文不假定其结论。这里取任意光滑射影原簇，用第 25 页的整体相对向量替代挠性假设，再用支撑最低权替代角积分估计。预印本的编号是 Hexagon 编号。

## 1　结论及保留的整系数区别

设 $X$ 光滑连通复射影，$\dim X=M=2n\ge4$，$L$ 很丰沛，$d$ 充分大。对一张很一般光滑 $Y\in |L^d|$，取任一 $\dim B\le n-1$ 的闭集。令
$$
         E_B=H^M(X,Y\setminus B),\qquad D_B=H^M_B(Y).
$$
$D_B(\mathbb Z)$ 是 $B$ 中各 $n-1$ 维不可约分量生成的自由整群。则第 25 页给出的有理霍奇提升实际上满足
$$
 \boxed{\ \
       \operatorname{Hom}_{\mathrm{MHS}_{\mathbb Z}}
          (\mathbb Z(-n), E_B(\mathbb Z)/{\rm tors})
                     \ \xrightarrow{\ \sim\ }\ D_B(\mathbb Z).\ }      \tag{1}
$$
右端按基本类隐含 Tate 型。取任何实际整循环 $Z$ 支撑在 $B$。其对应绝对投影 $\lambda_Z$ 在 $H^M(X,\mathbb Z)/{\rm tors}$ 中为整，在 $H^M(X,\mathbb Q)$ 中为有理代数。更精确地，可取 $\widehat\lambda_Z\in H^M(X,\mathbb Z)$ 代表它，使
$$
                 \widehat\lambda_Z|_Y=\operatorname{cl}_{\mathbb Z}(Z)
                        \qquad\text{包括挠分量}.                    \tag{2}
$$
未证明 $\lambda_Z$ 在 $X$ 上有**整代数**代表。也未证明 $\lambda_Z$ 的有理张成覆盖任意给定的原簇霍奇类。

## 2　只需消掉一份模整特征

仍按第 25 页，针对一批已标记的循环，用相对 Hilbert 分层取光滑连通准射影 $T$，光滑支配完整截面空间的开部，保证各相关对拓扑局部平凡，支撑基本类与换底相容。一般标记满足这些条件，可数多个不支配片同时避开。覆盖也可在最后切足够小。由 Nori 连通性得到
$$
          e\in W_M H^M(X\times T,\mathcal Y_T\setminus\mathcal B;\mathbb Q)
$$
为有理霍奇向量，纤维限制 $e_t$ 的带支撑分量是指定的整循环。唯一性也可直接得到。若同一很一般纤维上有两份有理霍奇提升，差来自 $E_\varnothing$，因为 $H_B^{M-1}(Y)=0$。有理霍奇差用 [Brosnan–Pearlstein–Schnell](https://arxiv.org/pdf/1002.4422#page=1) 铺开后是平坦截面。弱 Lefschetz 与 [Nori 连通性](https://arxiv.org/pdf/math/0403150#page=1) 使 $H^0(T,E_\varnothing)=H^M(X\times T,\mathcal Y_T)=0$。这些排除的轨迹仍然可数。

用整同调，
$$
 H_M(Y,Y\setminus B)\to H_M(X,Y\setminus B)
       \to H_M(X,Y)\to H_{M-1}(Y,Y\setminus B)=0.
$$
最后一项按定向流形中的闭集对偶为 $H^{M-1}(B,\mathbb Z)=0$。故对 $h\in H_M(X,Y;\mathbb Z)$ 可任选一份提升 $\widehat h$，定义
$$
                  \chi_t(h)=\langle e_t,\widehat h\rangle\bmod\mathbb Z .
                                                                     \tag{3}
$$
差来自第一项，$e_t$ 在第一项上的读数由整基本类给出。所以 (3) 定义良好，并在 $T$ 上平坦。若此特征恒零，则 $e_t$ 在整同调上的全部读数是整数。由整泛系数定理，它来自 $E_B(\mathbb Z)$，其整提升的支撑分量为指定的基本类，因为 $D_B(\mathbb Z)$ 无挠。忘支撑给 (2)。这里对相对整同调本身没有作无挠假设。

在 $T$ 上切一份有限 étale 多截面 $T'\to U\subset |L^d|$，可再缩小开集。只要在一个光滑参数点消掉这批全部分支的特征便足够。因为 $T$ 连通且 (3) 在其上平坦。

## 3　开支撑相对类的局部零值引理

这是使用一般 $X$ 时替代绝对平面类计算的步骤。设 $C$ 为光滑准射影曲线，$\bar C$ 为光滑射影紧化，$P=X\times\bar C$，$A=X\times C$。设 $V$ 光滑准射影，有态射 $V\to A$。给出
$$
                u\in W_M H^M(A,V;\mathbb Q),\qquad M>2 .
$$
取光滑射影紧化 $\bar V$，边界 $D$ 为简单正规交叉除子，且映射延伸至 $\bar V\to P$。可先闭合图再作不改动 $V$ 的解消。给定 $o\in D$，在足够小的适应坐标盘 $P_o\subset\bar V$ 中，任何 $M-1$ 维整循环 $T_0\subset P_o\setminus D$ 在 $P_o$ 中取填充。其像作为 $(P,V)$ 的相对链，必被 $u$ 的一份权 $M$ 以下延伸读成零。

证明如下。$u$ 的绝对像在 $W_MH^M(A)$，故来自 $H^M(P)$。任一这样的绝对延伸在 $V$ 上为零，因而可提到 $H^M(P,V)$。限制回 $(A,V)$ 与 $u$ 的差来自 $H^{M-1}(V)$，在源端同样可以调整。于是 $u$ 属于限制映射的像，由 [Deligne 权严格性](https://www.numdam.org/item/PMIHES_1971__40__5_0/) 可选
$$
                  \bar u\in W_MH^M(P,V),\qquad \bar u|_{(A,V)}=u .
$$
沿 $(\bar V,V)\to(P,V)$ 拉回，落到 $W_MH_D^M(\bar V)$。该最低权由
$$
                 \bigoplus_i H^{M-2}(D_i)(-1)
$$
的 Gysin 像张成。确实令 $v=\dim\bar V$，按支撑对偶转成 $H_{2v-M}(D)$ 的最低权，正规化 $\coprod D_i\to D$ 在此权满射。也可由闭分量并的 Mayer–Vietoris 逐次归纳，交的前一次同调权严格较大。每份 $D_i$ 在适应小盘中为空或可缩，$M-2>0$，故这些类在小盘的带支撑群中限制为零。由自然性得证。若 $o$ 在开部，结论更直接。

特别，若另有 $A$ 中相同边界的填充，且两份填充在 $P$ 中落入同一可缩邻域，它们在 $(P,V)$ 中是同一相对类。于是 $u$ 在后一份填充上的实际有理读数也为零。这里不需要假设未知有理类在 $X$ 上已有整支撑。

## 4　把一枚局部零值传给全部整同调

下一页构造一条退化直线、一个一般光滑小参数和
$$
            F\in H_M(X,Y;\mathbb Z),\qquad
                      (\partial F,\delta)=\pm1
$$
其中 $\delta$ 为一枚经实际路径搬运的普通消失球，并且每份分支都满足 $\chi_t(F)=0$。$\delta$ 的小圈 $h$ 可留在 $U$ 内。一般说，$U$ 的基本群满射到完整光滑截面底的基本群，因为删去额外的复正余维闭集后可移动任一闭路。全部分支的特征在单值下构成一个不变集合，因此对于任意单值 $g$、任一分支均有 $\chi_t(gF)=0$。

这里 $(h-1)F$ 正好是一枚带符号的整 Lefschetz 杯盘。可将参数移动到临近节点的小盘，此时对的局部单值在 Milnor 球外同痕于恒等，选取支持在稍大球内的代表。由相对对的切除，变化来自球与其光滑截面的 $H_M$，该群自由秩一，生成元为整杯盘。边界的 Picard–Lefschetz 公式给 $\pm\delta$，而 $\delta$ 与 $\partial F$ 交数为单位，故相对变化的系数必为 $\pm1$。这一步确定的是整相对类，不能仅在有理同调或仅在边界上推断。

完整判别式不可约，一般点具单节点。沿单节点开部搬运局部杯盘，再允许两端路径，得到所有带路径杯盘，至多相差符号。故每份 (3) 都杀掉全部这些杯盘。

## 5　任意原簇上杯盘的整生成

取一般 Lefschetz 铅笔，基轴 $C_0=Y\cap Y_\infty$ 光滑，$Y_\infty$ 为另一光滑成员。下面的相对 Thom 正合列给满射
$$
 H_M(X\setminus Y_\infty,Y\setminus C_0;\mathbb Z)
       \longrightarrow H_M(X,Y;\mathbb Z)
       \longrightarrow H_{M-2}(Y_\infty,C_0;\mathbb Z)=0 .
$$
可对 $Y_\infty$ 取与横截 $Y$ 相容的管状邻域，按法向定向实二盘得此列。末项为零由整弱 Lefschetz，因 $\dim Y_\infty=M-1$。设 $\widehat X$ 为沿基轴的吹起，上式第一箭头经过
$$
                  H_M(\widehat X\setminus\widehat Y_\infty,Y;\mathbb Z).
$$
理由是 $X\setminus Y_\infty$ 上吹起不改变对象，纳入左侧的铅笔总空间后再吹下正是原映射。这个铅笔总空间适当地映到仿射直线，按到有限多个临界值的不交路径作 Morse 附着，每个普通节点添一枚实 $M$ 维胞腔。所以该相对群由整杯盘生成，吹下也保持杯盘。这里没有要求 $H_{M-1}(X)$ 为零，亦不需要假设绝对同调无挠。由第 4 节即得 (1)。

## 6　严格可推出的整结论

写 $a=c_1(L)$，则每个所给 $Z$ 满足
$$
                i_*\operatorname{cl}_{\mathbb Z}(Z)
                        =d\,a\,\widehat\lambda_Z\quad\text{于 } H^{M+2}(X,\mathbb Z).
$$
若 $H^M(X,\mathbb Z)$ 无挠且全体有理代数类的整格已由实际整循环张成，则 $Y$ 上整循环的上同调像恰好是 $X$ 上整循环像的限制。一个无须附加猜想的例子是 $X$ 具有整 Chow 基底的光滑射影胞腔簇。对 $X=\mathbb P^{2n}$ 回到次数必须被 $d$ 整除。

若 $X$ 还有非零本原整代数类，$Y$ 上同调为零的整循环仍可能给非零本原绝对投影。此时 (1) 不意味着整个 Abel–Jacobi 映射为零。这里保留了原簇的本原项。
