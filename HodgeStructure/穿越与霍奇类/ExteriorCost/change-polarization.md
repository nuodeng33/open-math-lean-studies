# 余下的范数条件何时可以通过更换极化消去

下面把 [rStation 第 164 份，第 11.1 节](https://rstation.ai/problems/hodge_conjecture/papers/164) 对艾森斯坦域上相对秩三的做法扩展到任意全实次数，并说明只用一次层传输的必要性。该文已在相对秩三时转移了艾森斯坦第三外幂，不能将那一步另算新结论。

## 一　任意两处实符号可以同时更换

设 $R$ 为 $d$ 次全实数域。给定偶数个实嵌入，可以取 $b\in R^\times$ 使 $N_{R/\mathbb Q}(b)=1$，且恰好在指定嵌入为负。

只需取一对不同嵌入 $\tau_1,\tau_2$。令 $N$ 为 $R$ 的全实正规闭包，将 $\tau_j$ 延为 $N$ 的自同构 $\sigma_j$。取 $x\in N$ 在恒等处为负，在所有其它实处为正。这只需用实嵌入矩阵把 $\mathbb Q^{[N:\mathbb Q]}$ 的稠密性送到实空间。元素
$$
              b_j=N_{N/R}(\sigma_j^{-1}x)
$$
在 $\tau$ 处的符号是所有延拓 $\rho$ 的 $\rho\sigma_j^{-1}(x)$ 的符号之积，因此仅在 $\tau_j$ 为负。两者到 $\mathbb Q$ 的范数均为 $N_{N/\mathbb Q}(x)$。取 $b=b_1/b_2$ 即可。任意偶数组分成若干对后取乘积。

## 二　固定同一份数据时可达的判别式

设 $K$ 是任意虚二次域，$F=KR$，$g$ 是 $F/R$ 上秩 $r$ 的非退化 Hermite 型，取 $F$ 基记 $\delta=\det g\in R^\times$。令 $h=\operatorname{Tr}_{F/K}g$，负指数为 $s$。固定 $R$ 的本原元 $t$、首一极小多项式 $f$ 和 $\Delta=\operatorname{disc}(f)>0$。对全正 $a\in R$ 记 $h_a=\operatorname{Tr}_{F/K}(ag)$。在由 $1,t,\ldots,t^{d-1}$ 展开的基中
$$
                  \det_K h_a=\Delta^r N_{R/\mathbb Q}(\delta) N_{R/\mathbb Q}(a)^r.       \tag{1}
$$
把基变换到全部实嵌入可得分块对角矩阵，两个 Vandermonde 因子之积贡献 $\Delta^r$。若 $r$ 为偶数，式 (1) 在 $\mathbb Q^\times/N_{K/\mathbb Q}K^\times$ 中恒定。这里只讨论由全正标量产生的改变。

设 $r$ 为奇数，写 $e=d(d-1)/2$。则存在全正 $a$ 使 $(-1)^s\det_K h_a$ 是 $K$-范数，当且仅当
$$
     (-1)^{s+e}\in N_{R/\mathbb Q}R^\times\ N_{K/\mathbb Q}K^\times .                      \tag{2}
$$
确实，因 $N(f'(t))=(-1)^e\Delta$，有
$$
 (-1)^s\det_K h_a\ \equiv\
     (-1)^{s+e}\ N_{R/\mathbb Q}\!\left(f'(t)\delta a\right)
       \quad \pmod{N_{K/\mathbb Q}K^\times}.
$$
若 (2) 成立，取 $y\in R^\times$，使 $(-1)^{s+e}N(y)$ 为 $K$-范数。于是 $a_0=y/(f'(t)\delta)$ 范数为正。第一节给出 $b$，使 $a=a_0b$ 全正且 $N(a)=N(a_0)$，即得所求。反向直接由同余式得到。

特别地，若 $s\equiv e\pmod2$，可直接取 $a=b f'(t)/\delta$，用第一节令它全正。此时有真正的平方恒等式
$$
        (-1)^s\det_K h_a=
        \bigl(\Delta^r N_{R/\mathbb Q}(\delta)^{(1-r)/2}\bigr)^2 .
$$
对 $m=dr\equiv2\pmod4$ 且 $r$ 奇、签名 $(1,m-1)$ 或 $(m-1,1)$ 的情形总能这样做。

## 三　传输必须经过一次上同调

现在令 $X$ 是射影 K3，$K=\mathbb Q(i)$ 或 $\mathbb Q(\sqrt{-3})$ 嵌入 $T_X$ 的完整霍奇自同态域，$\dim_K T_X=6$。若有全实域 $R$ 使 $F=KR$ 包含在该域中，且 $r=\dim_F T_X$ 为奇数，则不需要原极化的范数条件。等价地，在完整自同态域的相对秩分别为一或三时都适用。若完整域相对 $K$ 为六次但不含实二次域，仍可直接取其全部实子域。

用伴随和迹配对，写出上述 $h,g$，在包含全纯二形式的嵌入取正号，故 $s=5$。此时 $(d,r)=(2,3)$ 或 $(6,1)$。第二节给出新的同一 Hodge 结构上的 $K$-Hermite 型 $h_a$，签名仍为 $(1,5)$，$-\det h_a$ 是范数。只改变极化，没有改变 $T_X$ 中的全纯线。按 [Landherr 分类，Gross 第 3 节](https://abel.math.harvard.edu/~gross/preprints/incoherent.pdf#page=6) 可以将它等距送入相应的分裂有理模型。

两个模型都是八点椭圆 K3。高斯域模型的秩十标记部分为 $U\perp\langle-2\rangle^8$，艾森斯坦域模型有四个双根、四个单根，秩十标记部分为 $U\perp A_2(-1)^4$。两者的正交补在有理数上均为 $U^2\perp\langle-1\rangle^8$。第二例用 $A_2\simeq\langle 2,6\rangle$ 和四平方恒等式，因 $2,6$ 均为四个有理平方之和，且非零。这个补格分别是两个域上 $\operatorname{diag}(1,-1,-1,-1,-1,-1)$ 的有理迹型。第 987 份的消去论证将迹型等距提升为存在域线性的 Hermite 等距。两族均有非空周期球开集，艾森斯坦族可用 [第 73 份第 5 节](https://rstation.ai/problems/hodge_conjecture/papers/73/v1)，高斯族见第 1034 份。按第 985 份的有理酉移动，将给定周期移入开集。由于原超越结构没有有理 $(1,1)$ 向量，所得 $Y$ 的整个标记补就是其超越部分。

因此有 $K$ 线性有理霍奇同构 $T_X\to T_Y$，但一般**不能直接用 Buskin 定理**。关键在于原曲面已经有第 982、985–987 份的一次来源和实际逆。具体地，令 $E$ 为相应椭圆曲线，$L$ 为其全纯线，$R_0$ 为反全纯线，$W$ 为 $K$ 在 $T$ 上含全纯二形式的片。$D_1=(R_0\otimes W)(1)$ 与共轭的合成在两侧均已是实际阿贝尔簇的一次直因子。高斯域此步用秩八模型，艾森斯坦域用秩十模型，均有维数余量。为明确特征方向，若用第 982 份的 $C_n:y^n=x(x-1)$，$n=3,4$，其本原特征对给出相应的椭圆同源因子。不变量中与全纯二形式配对的特征线只能反全纯，因为整个不变量已有余维一支撑。

上述霍奇同构张上固定椭圆槽后，给两份 $D_1$ 合成之间的有理霍奇同构。一次上同调的满忠实性把它和逆都变成代数对应。再张上固定椭圆的相反槽并用配对收回，便将原来的 $T_X\to T_Y$ 和逆代数化。或者直接在 $D_1$ 的幂上取所需的外幂和椭圆槽。没有使用极化不变的假设。

艾森斯坦分裂模型的第三外幂使用 [第 71 份](https://rstation.ai/problems/hodge_conjecture/papers/71/v1) 和 [第 73 份](https://rstation.ai/problems/hodge_conjecture/papers/73/v1) 的支撑构造，高斯分裂模型使用同目录的高斯八点手证。两者的第二外幂分别用第 73 份与第 1035 份。这样 $D_1,D_2,D_3$ 都有一次来源和代数逆。按第 1027–1031 份的判据得到所述 Kuga–Satake 与混合支撑结论。这里只传输具体来源，不假设代数性可以随任意有理霍奇同构自动传递。
