# 20　一枚整曲线输入如何得到四次整霍奇类

设 $X$ 为 $K3^{[2]}$ 型复射影四维簇。沿用 [19](./19-kernel.md) 的符号。令 $u\in N,\ u\equiv\delta\bmod2L$。本篇给出整代数循环实现
$$
                \boxed{\qquad s_u=\frac{u^2+C}{8},\qquad C=c_2(X)/3 .\qquad}
\tag{1}
$$
这部分不要求超越霍奇自同态只有标量。最后再用该假设得到整个整霍奇格的代数性。

## 1　一份偶倍与一份奇倍

先将 19 的层 $E$ 沿第二侧一点作 K 理论导出限制，记结果为 $E_x$。由 $\kappa_2(E_x)=-C/4$ 和 $c_1(E_x)=u$，
$$
                  c_2(E_x)=\frac{u^2+C}{4}=2s_u .
\tag{2}
$$
即使不用 (2)，$8s_u$ 也已由 19 的第二节整代数实现。剩下要实际构造一份奇倍。

$u/2\in L^\vee$ 是整泛函。令 $\gamma\in H^6(X,\mathbb Z)$ 为相应的 Poincaré 对偶类，满足
$$
                    \int_X \gamma t=(u,t)/2 \qquad(t\in L).
\tag{3}
$$
因 $u$ 为除子类，$\gamma$ 是整 $(3,3)$ 类。由 [Mongardi–Ottem 定理 0.1](https://arxiv.org/pdf/1805.12019#page=1)，可取有限份整曲线的带号整和 $\sum n_i Z_i$ 表示它。

在代数 K 群中写
$$
       P=\sum_i n_i[\mathcal O_{Z_i}],\qquad
       W=(p_1)_!\big([E]\cdot p_2^*P\big)\in K_0(X),
\tag{4}
$$
其中 $p_i:X\times X\to X$ 为投影。只用导出张量和适当推前，不要求交横截，也不要求曲线光滑。$\operatorname{ch}(P)$ 的首项在六次，等于 $\gamma$。设 $\chi=\chi(X,P)\in\mathbb Z$。因 $c_1(X)=0$，顶次陈特征积分为 $\chi$。故
$$
 e^{-u/2}\operatorname{ch}(P)\operatorname{td}(X)
       =\gamma+\left(\chi-\frac{Q(u)}2\right)[\mathrm{pt}].
\tag{5}
$$
特别是 $Q(u)\equiv-1\bmod4$，故调整后的顶次系数是半整数。

## 2　只需低次数据的完整推送

把 [19 式 (1)](./19-kernel.md) 代进 (4) 的 Grothendieck–Riemann–Roch，令
$$
 R=2\chi-Q(u),\qquad
 K=\rho\,(p_1)_*(q^{-1}_{12}\,p_2^*\gamma)=\rho u/2.
$$
后一个等号用的是 (3) 的**整格**归一。只保留输出的零、二、四次时，核中至多需六次分量，因为输入从六次开始、推前降八次。$\kappa_3(E)=0$ 正在此处使用。由此得到
$$
 \operatorname{ch}(W)_{\le4}
    =\left[e^{u/2}\left(R+K-\frac R8 C\right)\right]_{\le4}.
$$
因此
$$
 \begin{aligned}
 \mathrm{rk}(W)&=R\ \text{为奇数},\\
 c_1(W)&=Ru/2+K\in\mathbb Q u,\\
 \operatorname{ch}_2(W)&=R u^2/8+u K/2-R C/8,\\
 c_2(W)&=\frac{c_1(W)^2-u c_1(W)}2+R\,s_u .
 \end{aligned}
\tag{6}
$$
$W$ 是代数虚类，故其二陈在整 Chow 群中定义。第一项亦已是整除子乘积。具体地，令 $u=j u_0$、$u_0\in N$ 本原，$j$ 必奇。因 $c_1(W)$ 整且与 $u$ 共线，可写成 $k u_0$，$k\in\mathbb Z$。于是第一项为 $k(k-j)u_0^2/2$，系数整。

式 (6) 现在给出 $R s_u$ 的整代数代表。由 (2)，可直接使用
$$
           c_2(W)-\frac{k(k-j)}2u_0^2
                     -\frac{R-1}2 c_2(E_x)
\tag{7}
$$
作为 $s_u$ 的整代数循环。这是上同调类等式。推导时用了有理陈特征，最终可回到整上同调，因为 $H^4(X,\mathbb Z)$ 无挠。公式也允许 $\chi$ 或 $R$ 负。

## 3　任意秩的除子格

对任意 $n\in N$，同样向 $u+2n$ 应用上述构造。得到
$$
              y_u(n)=\frac{n^2-nu}{2}=s_{u+2n}-s_u-nu
$$
整代数。由此，若
$$
 \{\,A\in \operatorname{End}_{\rm Hdg}(T_\mathbb Q):
              (At,t')=(t,At')\text{ 对所有 }t,t'\,\}
               =\mathbb Q\,\mathrm{id},
\tag{8}
$$
则 $X$ 的所有整霍奇类均由整数代数循环给出。特别，$\operatorname{End}_{\rm Hdg}(T_\mathbb Q)=\mathbb Q$ 足够。

理由是 [01](./01-lattice.md) 和 [05 第一节](./05-unified.md) 的四次有理分解只用 $\mathrm{Sym}^2T$ 的霍奇线，即整组有理霍奇自同态中自伴部分。其余格论步骤不变。若 $N$ 含模二根基，四次格由除子乘积、$s_u$、$y_u(n)$ 生成。若 $N$ 不含模二根基，四次格由除子乘积和 $C$ 生成，已由 19 第二节得到。六次用同一整曲线定理，二次用 Lefschetz $(1,1)$，两端用整簇和一点。因此 (8) 下各次数齐备。

本篇不把 (8) 当作所有 $K3^{[2]}$ 型四维簇自动具备的条件。若出现非标量自伴超越霍奇自同态，(7) 仍给出 (1)，但还需处理包含额外超越分量的四次类。另见 [Shen 关于整生成元及线簇例子的第 5 节](https://arxiv.org/pdf/1206.2063#page=21)。本篇无优先权主张。
