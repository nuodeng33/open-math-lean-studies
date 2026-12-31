# 在任一固定奇维至少五维中实现完整的有限生成 Abel–Jacobi 像

本页为整提升的几何检验。依赖前两页的手证。所有同调零循环都要求整 Betti 类为零，包括挠部分。$\mathrm{CH}^n(Y)_{\rm hom}$ 和中间雅可比均取通常整系数约定。只说群的实际像，不说其在复环面中的闭包。

**结论。** 给定 $n\ge3$、$r\ge0$ 及任意有限阿贝尔群 $G$，存在光滑连通复射影 $(2n-1)$ 维簇 $Y$，使
$$
 \boxed{\quad
        \operatorname{im}\!\left(
             \mathrm{AJ}_Y:\mathrm{CH}^n(Y)_{\rm hom}\to J^n(Y)
                          \right)\simeq\mathbb Z^r\oplus G .
                       \quad}                                      \tag{1}
$$
还可使这个群在 $\mathrm{CH}^n(Y)_{\rm hom}$ 及整 Griffiths 群中均为直和因子。对于 $n=2$，同一构造给 $\mathbb Z^{r+1}\oplus G$。它没有给出一般的秩零三维例子。

## 1　带挠的相对格避免漏掉周期

先取任意 $X^{2n}$ 满足 $H^{2n-1}(X,\mathbb C)=0$，$Y$ 为第 27 页的很一般高次截面。$M=2n$。记
$$
 E^0=H^M(X,Y;\mathbb Z),\qquad
 P_{\mathbb Z}=\ker\bigl(i^*:H^M(X,\mathbb Z)\to H^M(Y,\mathbb Z)\bigr).
$$
这里 $P_{\mathbb Z}$ **保留挠元**。整弱 Lefschetz 给 $H_{M-1}(X,Y;\mathbb Z)=0$，故 $E^0$ 由泛系数定理无挠。于是有整正合列
$$
 0\to V_{\mathbb Z}
       :=H^{M-1}(Y,\mathbb Z)/i^*H^{M-1}(X,\mathbb Z)
         \to E^0\to P_{\mathbb Z}\to0 .
$$
首项是自由群，而被商掉的部分是挠群。所以 $V_{\mathbb Z}$ 恰是 $Y$ 的中次整上同调去挠格，$V_\mathbb C/(F^nV_\mathbb C+V_{\mathbb Z})$ 就是 $J^n(Y)$。若采用带 Tate 周期的记法，同时将格乘 $(2\pi i)^n$。

对 $\lambda\in P_{\mathbb Z}$，要求其复像为 $(n,n)$，允许复像为零。取一份整提升 $u$ 和一份 $F^n$ 内的复提升 $v$。记
$$
                \nu(\lambda)=[u_{\mathbb C}-v]\in J^n(Y).
$$
此同态在所给子群单射。若读数为零，可将 $u$ 减去一份整 $V$ 向量后使复像进入 $F^n$。这给闭相对群中的有理霍奇向量，第 27 页第 2 节已说明只能为零。因 $E^0$ 无挠，调整后的整向量也为零，故 $\lambda=0$，包括 $\lambda$ 本身是挠元的情况。若一开始将 $P_{\mathbb Z}$ 去挠，就会丢掉这里的非零有限阶像。

## 2　实际 Abel–Jacobi 与整提升

取同调为零的整循环 $Z$，$B$ 为其支撑。由第 27 页，$Z$ 有相应整霍奇提升 $e$，其绝对像记 $\lambda_Z\in P_{\mathbb Z}$。此处 $E_B(\mathbb Z)$ 本身也无挠，因为三元组中
$$
  H_{M-1}(Y,Y\setminus B)\to H_{M-1}(X,Y\setminus B)\to H_{M-1}(X,Y)
$$
两端均为零。又 $H^{M-1}_B(Y)=0$，所以 $E^0\to E_B(\mathbb Z)$ 为整单射。

在 $H^{M-1}(Y\setminus B)$ 中取带支撑类 $\beta_Z$ 的整提升 $u_Z$ 与复 $F^n$ 提升 $v_Z$。两份初值之差代表经典 Abel–Jacobi 值，可核 [Carlson 延拓与 Griffiths 积分的比较，命题 2.3.4](https://www.math.purdue.edu/~zhan4740/Thesis.pdf#page=56)。将两份初值经连接映射送到 $E_B$，符号统一为带支撑分量 $\beta_Z$。分别减去 $e$ 及 $e_\mathbb C$。所得两份来自 $E^0$，有同一个绝对分量 $-\lambda_Z$，第二份由滤过严格性仍可取在 $F^n$ 中。故按上述符号，
$$
                           \mathrm{AJ}_Y(Z)=-\nu(\lambda_Z).
$$
另一方面，若 $\lambda\in P_{\mathbb Z}$ 在 $X$ 上是整代数类，取整循环代表并与 $Y$ 适当相交，则截面循环同调为零，原带支撑整基本类就是它的相对提升，绝对像为 $\lambda$。因此只要 $P_{\mathbb Z}$ 的全部整霍奇元素已有整代数代表，完整 Abel–Jacobi 像就与它们的群抽象同构。

## 3　带指定有限群的原簇

取光滑射影曲面 $S$，$\pi_1(S)=G$。可由 [Godeaux–Serre 构造](https://arxiv.org/pdf/1709.01835#page=1) 得到。具体取足够多份 $G$ 的正则表示直和，射影空间中每个非单位元素的各特征射影空间余维至少三。在射影商上取足够多的一般很丰沛超平面，交成避开非自由轨道的光滑曲面 $S$。其逆像是射影空间内光滑完全交曲面，整 Lefschetz 给连通与单连通。上方覆盖自由，得指定基本群。$G=0$ 时可直接取 $\mathbb P^2$。

于是 $H^1(S,\mathbb C)=H^3(S,\mathbb C)=0$，且
$$
        H^2(S,\mathbb Z)_{\rm tors}
           \simeq\operatorname{Hom}(G,\mathbb Q/\mathbb Z)=:G^\vee.
$$
由整 $(1,1)$ 定理，此群全由线丛给出。并且 $H^1(S,\mathcal O_S)=0$，所以第一陈类在 $\operatorname{Pic}(S)$ 上单射，挠线丛与其陈类有完全相同的阶。

取 $X_0=S\times\mathbb P^{2n-2}$。设 $a$ 和 $h$ 分别为 $S$ 上很丰沛类的拉回及第二因子的超平面类。$H^{2n-1}(X_0,\mathbb C)=0$。中次的整 Künneth 分解为
$$
      \mathbb Z h^n\oplus H^2(S,\mathbb Z)h^{n-1}
                             \oplus \mathbb Z[\mathrm{pt}]h^{n-2}.
$$
因而整霍奇部分全由整循环生成，包括挠格 $G^\vee h^{n-1}$。对 $\lambda=u h^n+b h^{n-1}+v[\mathrm{pt}]h^{n-2}$，
$$
 (a+h)\lambda=
       u h^{n+1}+(u a+b)h^n+
               \bigl(\deg(a b)+v\bigr)[\mathrm{pt}]h^{n-1}.
$$
$n\ge3$ 时 $h^{n+1}\ne0$，有理核为零。$n=2$ 时 $h^3=0$，核在有理系数上由 $h^2-a h+a^2$ 生成，恰有一维，且为代数类。高次 $Y$ 的 $i_*:H^{2n}(Y,\mathbb Z)\to H^{2n+2}(X_0,\mathbb Z)$ 按对偶就是低次整弱 Lefschetz 同构。故 $P_{\mathbb Z}$ 恰为乘 $d(a+h)$ 的核，挠部分恰为 $G^\vee[d]$。

## 4　吹起精确增加自由秩

在 $X_0$ 上取 $r$ 个互不相交的中心 $\{s_i\}\times \mathbb P^{n-1}$，$s_i$ 两两不同。吹起为 $\rho:X\to X_0$。每个中心余维 $n+1$。每个中心在 $H^k(X,\mathbb Z)$ 增加
$$
                  \bigoplus_{j=1}^{n}
                      H^{k-2j}(\mathbb P^{n-1},\mathbb Z)(-j).
$$
这是整吹起分解，用例外除子的射影丛基 $1,\xi,\ldots,\xi^{n-1}$ 乘中心类后再作除子 Gysin 得到新增部分。可由吹起对与原对的相对同调比较和整射影丛公式直接推出。所有新增偶次均为整代数，无新增奇次或挠。$k=M$ 时 $j=1,\ldots,n$ 各一维，$k=M+2$ 时只有 $j=2,\ldots,n$ 各一维。$k=M-2$ 时则为 $j=1,\ldots,n-1$ 各一维。

取很丰沛的 $A'=t\,\rho^*(a+h)-\sum_i E_i$，$E_i$ 为例外除子。可选任意充分大的 $t$，例如还令 $t$ 与 $\exp G$ 互素。取很一般 $Y\in|dA'|$，$d$ 足够大且可被 $\exp G$ 整除。整 Gysin 同构仍适用。乘 $dA'$ 的有理秩由硬 Lefschetz 确定，中次到后两次满射。故自由核比 $X_0$ 正好多 $r$ 维。所有核向量均为霍奇型，这可由乘 $(A')^2$ 从 $M-2$ 到 $M+2$ 次的同构看出。其逆保持霍奇分次及有理结构，在 $(n,n)$ 对 $(n+1,n+1)$ 上给所需满射。两项中的新增部分全为 Tate，而 $X_0$ 上的核原本已全为霍奇型，所以没有额外的非霍奇核。

每份 $G^\vee$ 中次挠类仍是 $\rho^*(b h^{n-1})$，例外项与其乘积为零，因为限制到中心为零，故乘 $dA'$ 消掉整个挠群。新增格无挠。这里没有断言某一份任意选定的新例外生成元本身就被极化杀掉，用到的只是整个乘法的核秩及其型别。由结构定理，$P_{\mathbb Z}\simeq\mathbb Z^r\oplus G^\vee$，在 $n=2$ 时自由秩加一。所有整霍奇类在 $X$ 上仍整代数，且 $G^\vee$ 与有限阿贝尔群 $G$ 非典范同构。第 2 节给 (1)。

## 5　直和因子及独立的挠检验

取 $P_{\mathbb Z}$ 自由部分的一组整基及整代数代表。对挠部分，映射
$$
        b\longmapsto i^*\rho^*\big(c_1^{\mathrm{CH}}(L_b)h^{n-1}\big)
$$
直接在 Chow 群中定义，$L_b$ 是唯一的挠线丛，$c_1(L_b)=b$。它是群同态，且每个阶关系已经在 Chow 群中成立。由上面的 Abel–Jacobi 等式，其像中的阶恰好没有缩短。与自由基代表合并，即给完整 AJ 像的一份群截面。

该像是可数的。代数等价族由连通曲线上的变动给出，Abel–Jacobi 在光滑参数上连续，连通可数子集只能是点，故代数等价于零的循环全部被消掉。于是群截面也下降为整 Griffiths 群中的直和因子。此结论不控制 Abel–Jacobi 核的大小。

以 $n=2$、$r=0$、$S$ 为 Enriques 曲面、$d$ 为充分大的偶数为例，得到的像是 $\mathbb Z\oplus\mathbb Z/2$。非零二阶项直接由典范挠线丛与 $h$ 的积限制到 $Y$ 给出。此例亦说明把整相对提升直接解释为 Abel–Jacobi 全消失会错。
