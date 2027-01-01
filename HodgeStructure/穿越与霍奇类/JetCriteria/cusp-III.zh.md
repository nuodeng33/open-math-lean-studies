# 尖点整核（三）用两个固定的有限阶群同时读回每一余维

**工作手证，待复核。** 接 [II](./cusp-II.zh.md)。$G=\operatorname{Aut}(\mathbb C/\overline{\mathbb Q})$，$\Lambda\subset k^\times$ 非空，$h$ 为其有理秩，$n=\dim X$。记 $a_p$ 为原簇在余维 $p$ 的有理代数类空间维数。令 $\psi^r$ 表示**整 $K_0$ 的 Adams 运算**，$r\ge2$，在尖点积上用它本身的整运算。这与主册 W1399 的参数升幂 $f_r^*$ 有别。

## 一　整数特征多项式

对每个 $m\ge1$，有
$$
   \det(T-\psi^r\mid D_\mathbb C[m]^G)
               =\prod_{p=0}^{n}(T-r^{p+1})^{h a_p}
                             \pmod m .                             \tag{1}
$$
左边在有限自由 $\mathbb Z/m$ 模上计算。用 II 的整外积给出同构。仿射曲线上 $\psi^r(l(a))=l(ra)=r\,l(a)$，因为线丛变成第 $r$ 次张量幂。故在 $L_\Lambda\otimes\Gamma_k$ 上先有一个整算子
$$
              A_r(\lambda\otimes\operatorname{ch}_{HH}(F))
                         =r\lambda\otimes\operatorname{ch}_{HH}(\psi^r F),
$$
模 $m$ 后给出左边算子。Adams 运算由外幂的 Newton 多项式定义。在这里它的加法、乘法和线丛幂公式均可由旗丛分裂原理证明，沿射影丛的 $K_0$ 拉回单射，不必要求 $T$ 光滑。

在 $\Gamma_k\otimes\mathbb Q=\bigoplus_p A^p$ 上，$\operatorname{ch}_{HH}(\psi^r F)$ 的余维 $p$ 分量为原分量的 $r^p$ 倍。这直接对分裂线丛用指数式。因此 $A_r$ 在有理化后半单，整数特征多项式正是 (1) 的右边，遂得结论。

特别取任一素数 $\ell>n+1$，取 $r$ 模 $\ell$ 为乘法群生成元。对所有 $0\le p\le n$ 有
$$
       \dim_{\mathbb F_\ell}\ker(\psi^r-r^{p+1}\mid D_\mathbb C[\ell]^G)=h a_p. \tag{2}
$$
因为算子被整多项式 $\prod_{p=0}^n(T-r^{p+1})$ 零化，模 $\ell$ 后仍无重根。

## 二　小素数也能一次读准

固定 **同一** 运算 $\psi^2$，任取正整数 $c$，记
$$
 d_p=\prod_{\substack{0\le q\le n\\q\ne p}}|2^{q+1}-2^{p+1}|,
 \qquad
 N_p(c)=\#\ker(\psi^2-2^{p+1}\mid D_\mathbb C[c]^G).
$$
任意正整数 $m$，一旦 $d_p\mid c$，就有
$$
                  \boxed{\quad N_p(cm)/N_p(c)=m^{h a_p} .\quad}       \tag{3}
$$

证明取 $M=L_\Lambda\otimes\Gamma_k$，$B=A_2-2^{p+1}$。在 $B M_\mathbb Q$ 上，
$$
          f(B)=\prod_{q\ne p}(B-(2^{q+1}-2^{p+1}))=0 .
$$
对 $x\in M\cap BM_\mathbb Q$，此式给 $f(0)x\in BM$，且 $|f(0)|=d_p$。故 $B$ 全部非零 Smith 因子 $s_i$ 均整除 $d_p$，零因子恰有 $h a_p$ 个。模 $c$ 后核的阶为
$$
                  c^{h a_p}\prod_i\gcd(s_i,c).
$$
这给出 (3)。因此对固定维数，取 $c$ 为所有 $d_p$ 的最小公倍数，$m=2$ 即够。若只想用素数 $\ell$ 的幂，可取 $c=\ell^v$，$v=\max_p v_\ell(d_p)$，$m=\ell$。因子中其余素数不影响这两次核阶的比值。

## 三　有限群与原问题

令 $b_p=\dim_{\mathbb Q}(H^{2p}(X,\mathbb Q)\cap H^{p,p}(X))$。代数循环类有型 $(p,p)$，故
$$
              N_p(cm)\le m^{h b_p} N_p(c)
$$
在上节条件下成立。任取一次 $m\ge2$，等号在这一余维成立当且仅当原簇在该余维的有理霍奇猜想成立。这些判据的左边有明确的整丛及整运算含义。

全部余维一起检验更简洁。任意单个素数 $\ell$ 满足
$$
                 \#D_\mathbb C[\ell]^G\le\ell^{h\sum_p b_p},
$$
等号当且仅当 $X$ 的全部余维成立。取 $\Lambda=\{1\}$ 和 $\ell=2$，这变为一条固定尖点与二挠的式子，不必选择大素数。这里有限性指群的实际大小有限。尚无从 $X$ 方程枚举该群及判定所有等式的方法，也没有从霍奇条件独立构造足够多挠元。
