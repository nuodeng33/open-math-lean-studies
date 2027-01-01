# 任一传递置换集的全部子轨道长度，最小公倍数对数至多为对数的平方

记 $G$ 为任意有限群，$H$ 为指数 $n$ 的子群，$X=G/H$。沿 [147](./sum-orbit-anchor.md) 的记号
$$
            \Delta(X)=\operatorname{lcm}_{g\in G}
                               [H:H\cap gHg^{-1}].
$$

**手证定理。** 存在绝对常数 $C$，不依赖群阶和次数，使
$$
                       \log\Delta(X)\le C(\log n)^2 .                \tag{1}
$$
取自然对数。$n=1$ 时直接成立。证明采用有分类群论依赖的 [Maróti 定理 1.1](https://users.renyi.hu/~maroti/primitive.pdf#page=2)，另用 [Dixon–Mortimer 定理 5.2B 的小指数形式](https://laxarchive.org/lax-461425/Lax461425.DixonMortimer.html)。没有把群阶有小上界当作额外假设。

## 一　每一层只需处理小指数子群的轨道

取一条不能再插入中间子群的链
$$
                H=H_0<H_1<\cdots<H_s=G,\qquad
                        b_i=[H_i:H_{i-1}]\ (1\le i\le s).
$$
则 $\prod b_i=n$，且 $H_i$ 在 $H_i/H_{i-1}$ 上的忠实像 $P_i$ 是次数 $b_i$ 的本原置换群。固定任一 $g$。有
$$
       [H:H\cap gHg^{-1}]
             =\prod_{i=1}^s\,[H\cap gH_i g^{-1}:
                                      H\cap gH_{i-1}g^{-1}].
$$

第 $i$ 个因子恰为 $K_i=H_i\cap g^{-1}Hg$ 在 $H_i/H_{i-1}$ 基点的轨道长。它在 $P_i$ 中的像 $R_i$ 满足
$$
                   [P_i:R_i]\le[H_i:K_i]\le n.
$$
最后一项因 $K_i$ 是 $H_i$ 在原来 $n$ 点中某一点的稳定子。于是只需以下结论。

**本原层断言。** 设 $P$ 为次数 $b\ge2$ 的本原置换群，$n\ge b$。同时取**所有**指数 $\le n$ 的子群在该 $b$ 点集上的所有轨道长度，它们共同整除的一个正整数 $D$ 可以取到
$$
                         \log D\ll \log n\,\log b .                   \tag{2}
$$
一经证明，取各层的 $D_i$ 之积即得 (1)。注意每层不能只看一个点稳定子在本原群上的子轨道。实际传下的 $R_i$ 未必还是那种点稳定子。

## 二　次数很大的本原类

由上述 Maróti 定理，或者 $|P|\le\exp(O((\log b)^2))$，其中已吸收四个 Mathieu 例外；或者
$$
          A_m^r\ \le P\le S_m\wr S_r,\qquad b=\binom m l^r ,
$$
按 $r$ 份 $l$ 元子集的积作用，可取 $1\le l\le m/2$。第一类直接取 $D=|P|$。以下论第二类。

置 $A=\lceil\log_2 n\rceil+6$。若 $m<4A$，直接用 $|P|\le(m!)^r r!$，因为
$$
              \log |P|\le r m\log m+r\log r
                       \ll\log n\,\log b .
$$
这里用 $\log b\ge r\log m$ 和 $r\le\log_2 b$。

设 $m\ge4A$。任取 $R\le P$，$[P:R]\le n$。对每个 $j=1,\ldots,r$，令 $L_j$ 为 $R$ 与第 $j$ 份单独的 $A_m$ 相交。则 $L_j$ 在该 $A_m$ 内指数至多 $n$，在 $S_m$ 中指数至多 $2n$。因为
$$
             2n<\min\left\{\binom m A,\ \tfrac12
                                         \binom m{\lfloor m/2\rfloor}\right\},
$$
数值由 $\binom m A\ge(m/A)^A$ 和中央最大值得到。小指数定理给一份 $a_j<A$ 的标号集 $T_j$，使得 $L_j$ 含余下全部位置上的交错群。取最小这样的 $T_j$。它唯一，理由和 [144](./sum-cm-omit.md) 一样，任两份的补集有至少两个公共元素，故可以取交。

## 三　给所有小指数子群同时取分母

记 $R_0=R\cap A_m^r$，则 $[R:R_0]$ 整除 $2^r r!$。$R_0$ 正规化每个 $L_j$，从而逐份保持 $T_j$。于是
$$
 \prod_{j=1}^r A_{[m]\setminus T_j}
            =M\ \le R_0\le
                 \prod_{j=1}^r(S_{T_j}\times S_{[m]\setminus T_j}).
$$
左端是正规子群且 $[R_0:M]$ 整除 $(2A!)^r$。这里允许右边再有跨块的相关约束，只用了指数的整除性。

任取一个点 $(U_j)_{1\le j\le r}$，各 $U_j$ 大小 $l$。置 $u_j=|U_j\cap T_j|$。交错群在大块内的各定长子集上传递，所以 $M$ 轨道长为
$$
                            \prod_{j=1}^r \binom{m-a_j}{l-u_j}.
$$
$R$ 轨道长度整除上式乘 $[R:R_0][R_0:M]$，直接按点稳定子链即可。因此只须对所有可能的 $0\le a<A,\ 0\le u\le a$ 所给的非零二项式取共同倍数。

记 $(t)_c=t(t-1)\cdots(t-c+1)$，$(t)_0=1$。由
$$
       \binom{m-a}{l-u}=\binom ml
                      \frac{(l)_u(m-l)_{a-u}}{(m)_a},
$$
知每一项均整除
$$
                  D_0=\binom ml
                    (l)_{\min(l,A)} (m-l)_{\min(m-l,A)} .
$$

于是与 $R$ 和所取点完全无关的
$$
                     D=2^r r!\,(2A!)^r D_0^r
$$
即可同时使用。其对数至多
$$
                O\left(r\log(2r)+rA\log m+\log b\right)
                    \ll\log n\,\log b ,
$$
因为 $A\le m$，$r\log m\le\log b$ 且 $A=O(\log n)$。证毕。

## 四　不需要额外群假设的整格结论

在 [147](./sum-orbit-anchor.md) 的原表上，令点数为 $b$，各项上界 $h\ge1$，置
$$
                   L=\log(2bh+1),\qquad R=L+\log^2(2b).
$$
(1) 作用于每个原轨道，其大小至多 $b$。故维数 $d$ 的每个简单类型所需整数向量最大范数的对数为 $O(d R)$。不需要第一份群表示是本原作用，也不要求不同轨道的分母一起取最小公倍数。与主册 1500 的盒估计在 $D=\lceil\sqrt{bL/R}\rceil$ 交换，得到全部整核的一范数生成上界
$$
             \boxed{\quad\log L_{\mathrm{gen}}
                     \ll \sqrt{bL\,\big(L+\log^2(2b)\big)}.\quad}
$$

取整造成的 $O(R)$ 已吸收，因 $R/L=O(1+\log(2b))=O(b)$。特别 $h\le b^{O(1)}$ 时即为
$$
                             O(\sqrt b\,(\log(2b))^{3/2}).
$$
代回主册 1501–1504 的从极大环面到整个群的收缩构造，只多一份多项式因子，不改这个对数上界。因此对任意有限批光滑复射影簇，用全部上同调总维数 $b$ 计，全部混合幂的通常有理霍奇猜想只须检验到这个对数长度。该句允许任意多中间收缩。没有代替一般原簇上短积循环的构造，也不将 [141](./sum-cm-walsh.md) 的一次维数下界当成完整贝蒂数的下界。
