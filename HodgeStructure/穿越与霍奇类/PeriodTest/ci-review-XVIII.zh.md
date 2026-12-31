# 非约化完全交的独立复核 XVIII　任意固定环境中省去大分量估计与有限阶换理想

在完成 XVI、XVII 后读到主线 W1152 和 PeriodTest/10、11。本稿说明相同 $d^{n+3}$ 量级也可在一般环境中用另一种选择达到。只对这里的应用而言，无须给出任意既定完全交的分量次数界。PeriodTest/11 的独立几何引理所处理的范围更广。

## 一　弱 Lefschetz 足以使一般选择在 $X$ 上仍有正确余维

设 $Y\subset\mathbb P^M$ 固定光滑射影簇，$\dim Y=p=2n+1$，$H$ 为嵌入极化，$X\in |dH|$ 光滑。取 $1\le k\le n$，$0<a<d$，齐次子空间 $K\subseteq H^0(Y,aH)$ 满足
$$
                    \operatorname{codim} K < \binom{a+p-k+1}{p-k+1}.
 \tag{1}
$$
则 $K$ 的基点集在 $X$ 上余维至少 $k$。否则取其一份不可约约化分量 $D$，$\dim D\ge p-k$。若严格大于，用 $p-k+2$ 枚代数无关的一次式即矛盾。若等号，$D$ 在 $X$ 上余维 $k-1<n$，由整弱 Lefschetz，
$$
        [D]=i^*\beta,\quad \beta\in H^{2(k-1)}(Y,\mathbb Z),
        \qquad
        \deg D=d\int_Y \beta H^{p-k+1}\ \in d\mathbb Z_{>0}.
$$
不需要 $\beta$ 代数。将 $D$ 一般线性投影到 $\mathbb P^{p-k+1}$，得到同次的超曲面。证明见 XVII，对常值嵌入空间的维数无限制。故至少有 (1) 右端那么多独立的 $a$ 次限制，仍矛盾。选一般 $k$ 枚方程，在 $X$ 上给出余维 $k$，在 $Y$ 上也给出余维 $k$。后断言也可由 $X$ 丰沛及相交维数直接看出。

这一步可直接替换 PeriodTest/10 有限前段的选择。初始理想和每个 $B_M$ 的选取均在 $a<d$ 范围内，式 (4) 正好是 (1)，因为 $r_*=p-k$。乘积理想的基点为有限并，既有的 $X$ 上维数界保持。重新选一般 $k$ 枚时同样保持。无穷后段只须在 $Y$ 上选方程，不再需要 $a<d$。最后所得 $W\cap X$ 维数至多 $n+l-1$，不必另行排除大分量。

## 二　一次取到有限前段所需的共同理想

沿用 PeriodTest/10 的一般环境记号，$k=n+1-l$，$1\le l\le n$。可把它的 §3 改成以下一段。先固定很小 $\eta>0$ 满足 §2，令 $a=\lfloor\eta d\rfloor$。固定 $m_0$ 使 $K_Y(m_0H)$ 全局生成，取有限组生成截面 $\omega_j$。在固定的**环境多项式环** $R=\mathbb C[z_0,\ldots,z_M]$ 中，定义
$$
     L_{r,j}(P)=
        \frac{(n+r)!}{n!}\int_\lambda
        \operatorname{Res}_{X}\frac{\omega_j P|_Y}{F^{n+r+1}},
            \quad \deg P=(n+r+1)d-m_0 .
$$
为 $F$ 取次数 $d$ 的环境提升。次数充分大时 $R_d\to H^0(Y,dH)$ 满射，真实解析分支在 $R_d$ 原像的余维仍是 $\gamma$。XVI 的证明逐字适用，只需把 $q$ 换成 $nd-m_0$，$D_i$ 换成 $\dim R_i$。事实上先微分的是 $\omega_j P/F^n$ 的留数，它处在 $F^{n+1}$，故对平坦保持 $(n,n)$ 型的 $\lambda$ 消失。所有 $r$ 只取 $0,\ldots,l$，所以
$$
       \operatorname{codim}_{R_a}
         \bigcap_j(\operatorname{Ann} L_{l,j})_a
                   \le C(Y,n,l,\eta)\gamma .
$$
截面组有限不随 $d$ 变化。上述交包含所有限制到 $Y$ 为零的多项式。因 Serre 消失，$d$ 充分大时所有相关补足次数均可由 $R$ 限制，且 $K_Y(tH)$ 的截面由所选 $\omega_j$ 乘这些环境多项式张成。故这个低次交在 $Y$ 上的像 $K$ 满足
$$
                     K\subseteq (E_r)_a\qquad (0\le r\le l).
$$
也可直接用 $L_{l,j}(F P)=(n+l)L_{l-1,j}(P)$ 逐步核实。

当 $\gamma\le c_l d^{n+l+1}$ 且 $c_l$ 足够小，因 $p-k+1=n+l+1$，第一节的 (1) 成立。取 $K$ 中一般 $k$ 份生成 $J$。得到 $J\subset E_r$ 对所有有限前段 $0\le r\le l$，尤其 $J^{r+1}\subset E_r$，生成次数直接为 $a\le\eta d$。后面可直接接 PeriodTest/10 的 §4 起，无需在前 $l$ 步反复换理想。若 $E_r$ 约定只包含不超过截断次数的齐次块，上述包含同样仅按需用到的次数理解。

在 $Y=\mathbb P^{2n+1}$ 时，XVII 完全不用无穷后段和单值论证。本文的一般环境替代法仍需后段，且在一般环境只得到消失投影，不能把环境的逆 Lefschetz 项当成已知代数。
