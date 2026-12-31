# 打开边界后的一般截面族，固定相对类完全来自基点集

这是对主线提出的紧支撑 Gysin 复形的独立推导。关键简化是把边界上的锥直接认成一个仿射簇的**普通**上同调。无须对奇异开对调用额外的弱 Lefschetz 定理。

## 1　输入和结论

令 $X$ 是光滑连通复射影簇，$\dim X=M=2n\ge2$。$L$ 很丰沛，额外假设 $K_X\otimes L$ 无基点，故固定极化的充分高幂可以使用。$W\subsetneq X$ 非空闭集，不要求局部完全交。取 $F$ 使 $Y_0=V(F)$ 光滑且横截 $W$ 的一份 Whitney 分层。$B=Y_0\cap W$。向量子空间 $A\subset H^0(X,L)$ 的全部截面沿 $W$ 的一阶喷射为零，并在 $X^\circ=X\setminus W$ 任一点分离二阶喷射，在任意两不同点独立分离一阶喷射。记
$$
            a=\dim A,\quad Y_s=V(F+s),\quad Y_s^\circ=Y_s\setminus B,
            \quad U=\{s:Y_s\text{ 光滑}\}.
$$
$W$ 非空和固定的一阶喷射确保 $F+s$ 不恒零。所有成员沿 $B$ 光滑，且和 $W$ 横截的性质一致。全族在 $U$ 上的局部系统由适当的分层局部平凡性得到，也可在保持 $B$ 的纤维对上作同痕延拓。以下任取 $s\in U$，系数为有理数。

**手证结论。**
$$
 H^M(X^\circ,Y_s^\circ)^{\pi_1(U,s)}=0,\qquad
 H_W^M(X)\xrightarrow{\ \sim\ }H^M(X,Y_s^\circ)^{\pi_1(U,s)}.         \tag{1}
$$
因此恰能在 $W$ 上支撑的类可通过这份固定相对类空间取回。尤其在 $\dim W\le n+1$ 时，其中的有理霍奇目标均代数。即使 $W$ 只是集合，任意极化下选出其有限齐次定义式并取充分高次 $d$ 后，$A=(I_W^2)_d$ 即满足所需喷射分离。

## 2　边界锥的直接比较

$x\notin W$ 的关联空间记作 $T^\circ$，$\pi:T^\circ\to A$。$T^\circ$ 在 $X^\circ$ 上是仿射丛，且为 $X^\circ\times A$ 中光滑 Cartier 除子。取
$$
 \mathcal C=\operatorname{cone}
     \{R\pi_!\mathbb Q_{T^\circ}[-2]\longrightarrow
                     R{\rm pr}_{A!}\mathbb Q_{X^\circ\times A}\},
$$
箭头为有序实余维二的复定向 Gysin。取全空间紧支撑，箭头是同构。确实，按光滑空间对偶，箭头的对偶是 $H^\ast(X^\circ\times A)\to H^\ast(T^\circ)$，两者在 $X^\circ$ 上都是纤维可缩的仿射丛。故
$$
                          R\Gamma_c(A,\mathcal C)=0.                \tag{2}
$$

把 $T^\circ$ 补成完整关联族，得到闭环境复形 $\overline{\mathcal C}$，同时取在 $W\times A$ 上的边界锥 $\mathcal C_{\partial}$。三个锥按开闭分解形成三角。Gysin 态射来自截面的相对 Thom 类，拉到各处仍为同一截面的支撑类。特别拉到奇异参数时的箭头是 $H^{j-2}(Y_s)\to H^j(X)$，由与 $Y_s$ 的带重基本循环配对再推前得到，不假设奇异纤维有普通 Poincaré 对偶。这个描述也可先在支撑上用线丛零截面的 Thom 类，再忘支撑。

对每个参数，在 $W$ 上，因沿 Whitney 分层横截，$B\hookrightarrow W$ 为实余维二的正常非奇异嵌入。局部取以 $F$ 为法向坐标的一份邻域，分层同痕定理给出到小盘的局部平凡化。法向复定向使
$$
                     \mathbb Q_B[-2]\simeq i_B^!\mathbb Q_W .
$$
由开闭三角，
$$
 (\mathcal C_{\partial})_s\simeq
    \operatorname{cone}\{R\Gamma(B)[-2]\to R\Gamma(W)\}
                    \simeq R\Gamma(W\setminus B,\mathbb Q).         \tag{3}
$$
$W\setminus B$ 是仿射簇，维数至多 $M-1$。由 [Andreotti–Frankel–Hamm 定理](https://arxiv.org/abs/2505.01906) 其普通上同调在 $j\ge M$ 为零。因此
$$
                       H^j(\mathcal C_s)=H^j(\overline{\mathcal C}_s)
                         \qquad(j\ge M+1).                        \tag{4}
$$
论证并未把 $W$ 的普通上同调与同调直接对偶到互补次数。若 $\dim W\le M-2$，式 (4) 还可包含 $j=M$。该行在 $\dim W=M-1$ 时不能随意删去边界贡献。

## 3　奇异纤维高次上界

设 $D=\dim_{\mathbb C}\mathrm{Sing}\,Y_s$。选一条过 $s$ 的小盘使邻近纤维光滑。其局部光滑纤维为 $M-1$ 维光滑 Stein 簇的截断，故 Milnor 纤维上同调止于 $M-1$。这里允许总空间有奇点。可用坐标小开球内的光滑解析闭子簇，它是 Stein，普通闭球模型与其同伦等价。附近圈的茎由这些局部纤维给出。消失圈复形按未平移约定，茎的上同调止于 $M-1$，且支撑于奇点集。紧致性和支撑实维数 $2D$ 给消失圈超上同调止于 $M-1+2D$。使用 [附近圈和消失圈的标准三角](https://arxiv.org/abs/2105.13069)，得到
$$
       H^j(Y_s)\longrightarrow H^j(Y_{s'})
                   \quad(j>M+2D)\quad\text{为同构}.                \tag{5}
$$
与到 $X$ 的 Gysin 相容可由配对检查。限制自 $X$ 的类在特化中保持，特化还保持整个 Cartier 除子的带重顶次积分。故只在需要的高次使用 (5)，不要求奇异纤维与光滑纤维所有次数同构。

在一份余维 $c\ge2$ 的参数层上，有 $D\le c-2$，层的选取与奇点纤维维数相容。理由是奇点关联是 $X^\circ$ 上维数 $a-1$ 的不可约仿射丛，一般参数只有唯一普通双点。正维奇点纤维的逆像是其中真闭集，维数至多 $a-2$。若 $D=0$ 不等式也成立。因此当 $j\ge M+2c-1$ 时，$j-2\ge M+2c-3>M+2D$。闭锥的两份普通上同调均可和邻近光滑纤维比较。对光滑纤维，$H^i(Y_{s'})\to H^{i+2}(X)$ 在 $i\ge M$ 为同构，在 $i=M-1$ 满射，由普通弱 Lefschetz、硬 Lefschetz 与投影公式即可。故
$$
     H^j(\mathcal C_s)=0\quad(j\ge M+2c-1,\ c\ge2).                \tag{6}
$$

余维一的一般参数只有一个普通双点。这里 $H^{M-1}(Y_s)\to H^{M+1}(X)$ 满射仍直接由来自 $X$ 的限制及乘 $c_1(L)$ 的同构得到。对 $H^M(Y_s)$，还需消失球非零。取在奇点不消失的 $\omega\in H^0(X,K_X\otimes L)$，邻近光滑成员的全纯顶形式 $\operatorname{Res}(\omega/(F+s'))$ 在局部 Morse 坐标 $\sum x_i^2=t$ 的实消失球上积分。令 $x_i=\sqrt t\,y_i$，得到非零常数乘
$$
                        t^{M/2-1}(1+O(\sqrt t)).
$$
非零首项来自球面标准体积，规范系数取决于 $\omega$ 在奇点的取值。故 $H^{M-1}(Y_{s'})$ 到唯一的局部消失上同调满射，$H^M(Y_s)\to H^M(Y_{s'})$ 同构。连同 (5) 的更高次数，得 (6) 在 $c=1$ 上同样成立。余维一层仅取一般部，其余可列入更高余维层。

## 4　从总紧支撑读出固定向量

在 $U$ 上，(4) 及光滑闭锥计算给 $H^j(\mathcal C_s)=0$ 当 $j>M$。令 $\Delta=A\setminus U$。每个余维 $c$ 层的紧支撑维数至多 $2(a-c)$，结合 (6)，得
$$
               H_c^{2a+M-1}(\Delta,\mathcal C|_\Delta)=0 .
$$
因此 (2) 与开闭三角给
$$
             0=H_c^{2a+M}(U,\mathcal C|_U)
                =H_c^{2a}(U,\mathcal H^M\mathcal C|_U).
$$
最高项等式用谱序列，入射项必用更高的层上同调，出射项超出实维数。对光滑纤维按 Poincaré 对偶，
$$
               H^j(\mathcal C_s)^\vee=H^{2M-j}(X^\circ,Y_s^\circ),
$$
故最高紧支撑对偶就是 (1) 第一项。更低相对次数也为零。对 $Y_s^\circ\subset X^\circ\subset X$ 取三元组长正合列，$H_W^M(X)$ 单射进 $H^M(X,Y_s^\circ)$，其商嵌入固定向量为零的 $H^M(X^\circ,Y_s^\circ)$。所以 (1) 第二项也成立。

## 5　与未打开边界的区别

对保留完整 $Y_s$ 的族，支撑类还要满足与 $Y_s$ 的精细 Gysin 约束。在横截假设下，$H_M(W)\to H_{M-2}(B)$ 单射，因其核来自仿射簇 $W\setminus B$ 的 $H_M$。因此原来完整截面的固定相对类不能自动给出所有支撑方向。打开 $B$ 正是删除这个额外约束。这里得到了指定系统的恒等式，还没有证明每份原类都能挑到所需的低维支撑。
