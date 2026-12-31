# 不经过低次概形识别的线性范围复证

本页替换线性次数笔记的两个代数几何输入，保留 Otwinowska 的周期微分恒等式。**只使用 Macaulay 增长、对偶和线性投影，不调用她的引理 2、3 或约化理想生成次数引理。** 仍然得到 $d\ge Cb$ 时支撑次数至多 $(1+\varepsilon)b$。以下沿用那份笔记的 $N,n,S,K_j,u,m_0,s_0,E_r,\widehat E_r,D_r,\eta,\gamma,\Theta,J,W$ 与式 (2) 至 (6)。

## 1　统一控制任意阶的冒号

考虑 $\widehat E_0$ 本身，或 $r\ge1$ 时
$$
                 I=(\widehat E_r:P Q),\qquad
       P,Q\in E_{r-1},\qquad \deg P,\deg Q\le r\gamma .
$$
只考虑 $I$ 为真的情形。对第一种记 $l=1$，第二种记 $l=r$。令 $t=l\gamma$。按微分恒等式 $\Theta\subset I_d$，故 $h_I(d)=\dim S_d/I_d\le b d^n/n!$。$I$ 是至多 $u$ 个 Gorenstein 理想 $I_j$ 的交，各自 socle 次数为 $D$，第一种为 $(n+1)d-m_0$，第二种为 $D_r-\deg P-\deg Q$。统一满足
$$
                  d\le D-t\le(n+2)ld
$$
只用 $\gamma\le\eta d,\ 3\eta<1,\ n\ge1$ 和 $d$ 足够大。因此对所有 $l$ 同时有
$$
         h_I(t)\le\sum_j h_{I_j}(t)=\sum_j h_{I_j}(D-t).             \tag{7}
$$
这里用的是各商环自己的完美配对，未假设交理想的商环也 Gorenstein。

设 $T\subset S$ 是选定很丰沛嵌入的一次元生成子环。Serre 消失给 $S_k=T_k$ 对一切 $k\ge d$ 成立，增大同一个固定下界即可。对 $T/(I_j\cap T)$ 用 [Macaulay 增长定理](https://msp.org/ant/2015/9-7/ant-v9-n7-p.pdf#page=22)。取 $p=2b$，因 $d\ge Cb$ 且 $C$ 足够大，
$$
  h_{I_j}(d)\le \frac{b d^n}{n!}
       \le \sum_{a=0}^{p-1}\binom{d-a+n}{d-a}.
$$
最后一步用 $2(1-2/C)^n\ge1$。右边已是合法的 Macaulay 二项展开，$p<d$。故对任意 $k\ge d$，
$$
          h_{I_j}(k)\le \sum_{a=0}^{p-1}\binom{k-a+n}{k-a}
                 \le 2b\binom{k+n}{n}.
$$
代入 (7) 得
$$
        h_I(t)\le C_1 b (ld)^n,\qquad C_1=2u(2n+2)^n/n!.
$$
而 $t\ge\eta ld/2$。调大 $C$ 后 $h_I(t)<\binom{t+n+1}{n+1}$ 对全部 $l$ 成立。若 $I_t$ 的基点集含有维数至少 $n+1$ 的分量，取 $n+2$ 个在该分量上代数独立的线性式即可违反这个不等式。故 $\dim\operatorname{Bs}(I_t)\le n$。

在低次平方的反证中，这允许选择 $N-n+1$ 份 **$r\gamma$ 次** 的式子，其公共零点维数至多 $n$。先前式 (4) 的右边已预留 $(N-n+1)r\gamma$，故仍得到同一矛盾。对 $\widehat E_0$ 则直接得到 $\dim W\le n$。于是 $J^{r+1}\subset E_r$ 和仿射族 $F+(J^2)_d$ 的单值论证原样成立。若 $W$ 更小、为空或有低维分量，该论证没有额外条件，式 (6) 仍只保留顶维的公共分量。

## 2　把支撑次数先压到 $O(b)$

已经知道 $N=2n$ 且 $\lambda$ 在 $X$ 上由 $W\cap X$ 的 $n$ 维分量的消失投影张成。令 $B$ 为这些互异分量的约化并，次数 $k$。所有 $(E_0)_\gamma$ 的式子消于 $B$，因此 $B$ 的齐次坐标环的 Hilbert 函数满足
$$
     h_B(\gamma)\le h_{\widehat E_0}(\gamma)\le C_1 b d^n .          \tag{8}
$$
固定嵌入 $Y\subset\mathbb P^A$。任一纯 $n$ 维、约化、次数 $k$ 的射影集 $B$，都满足
$$
          h_B(t)\ge\sum_{j=0}^{\min(k,t+1)-1}\binom{t-j+n}{n}.       \tag{9}
$$
确实一般线性投影到 $\mathbb P^{n+1}$ 在每个分量上一般一一，且不同分量的像不同。对一对不同点，投影后相同的条件余维 $n+1$，所以一般投影的重合点对维数至多 $2n-(n+1)=n-1$，中心也避开 $B$。在特征零这给出上述一般一一性。因而像是次数 $k$ 的约化超曲面。其坐标环嵌入 $B$ 的坐标环，取维数得 (9)。

在 (9) 只留前 $\min(k,\lfloor\gamma/2\rfloor)$ 项，每项至少 $(\gamma/2)^n/n!$。结合 (8)，得到 $\min(k,\lfloor\gamma/2\rfloor)\le C_2 b$，其中 $C_2$ 固定。再放大 $C$ 使 $\lfloor\gamma/2\rfloor>C_2 b$，便有 $k\le C_2 b$。

## 3　用参数计数把常数压到 $1+\varepsilon$

上述 $B$ 可以在 $Y$ 上按集合用 $N+2$ 张投影锥截出，每张次数 $k$。对任意外点，存在一般投影使之不落在 $B$ 的像中，因重合条件余维 $n+1>\dim B$。从 $Y\setminus B$ 开始逐步降低剩余集合的维数，至多 $N+2$ 步即为空。这里不要求 $B$ 的理想由这些式子生成，不要求约化地截出。

每张锥只需一组 $n+2$ 个线性式与一份 $n+2$ 变量的 $k$ 次式作参数。总参数维数至多
$$
            (N+2)\left((n+2)(A+1)+\binom{k+n+1}{n+1}\right)
                 \le C_3 k^{n+1}.
$$
对足够大的 $C$ 已有 $k<d$。由 (9)，经过 $B$ 的方程在 $S_d$ 中的余维至少
$$
          H(k,d)=\sum_{j=0}^{k-1}\binom{d-j+n}{n}
                          \ge k(d-k)^n/n! .
$$
为避免未说明的平坦性，可直接在上述锥参数中保留公共点集上存在 $H(k,d)$ 个点、对 $S_d$ 的评价线性无关的参数。这是可构造条件，由选点并投影得到。真实的 $B$ 满足它，因为约化点集的全部评价张成限制映射的对偶像。要求待选方程消于公共点集也是可构造的，取存在不消失点条件的补集即可。这样得到的关联向 $S_d$ 投影后，闭包余维至少
$$
       H(k,d)-C_3 k^{n+1}
            \ge \frac{k d^n}{n!}
                \big((1-k/d)^n-n!C_3(k/d)^n\big).
$$
选 $C$ 使括号在 $k/d\le C_2/C$ 上严格大于 $1/(1+\varepsilon)$。若 $k>(1+\varepsilon)b$，则关联投影的闭包余维严格大于所选解析分支的余维上界。这样的 $k$ 只有有限多个，故这些闭包均可在取很一般点时避开。于是该分支很一般点上的真实支撑总次数满足 $k\le(1+\varepsilon)b$。再由前一份的专门化论证回到给定点。

## 4　依赖与待查项

本页与原稿的消失、仿射族和专门化各节合用，给出同一线性范围。除 [Otwinowska §1 与命题 1](https://arxiv.org/pdf/math/0401092#page=4) 中的留数描述和反复微分恒等式外，不需原稿的第 5 至 7 节的结论。特别，阶数 $r$ 无上界，不能把 (7) 的 $ld$ 当成固定倍的 $d$ 再吞进依赖 $r$ 的常数。正是同时把用于基点的次数换成 $r\gamma$ 才保证了 (4) 的一致性。两份均为手证，尚待独立复审。
