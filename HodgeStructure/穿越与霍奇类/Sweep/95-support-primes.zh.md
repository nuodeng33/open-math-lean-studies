# 一个固定整数控制所有次数上的支撑差距

用[第 94 份](./94-support-tests.zh.md)的记号。下面假设 $X$ 的三次硬 Lefschetz 逆由有理代数对应实现。这是标准猜想的一项，不对任意四维簇擅自采用。若 $H^3(X,\mathbb Q)=0$，这一假设自动满足。记 $h=c_1(L)$。

取一份整对应 $\Lambda\in\mathrm{CH}^3(X\times X)$ 和 $a>0$，使
$$
                \Lambda_*(h\smile-)=a\,\mathrm{id}
                                  \quad\text{在 } H^3(X,\mathbb Q).
$$
记 $t=\exp H^4(X,\mathbb Z)_{\rm tors}$，群零则取一。则对每一个 $d\ge5$ 的很一般截面，
$$
 \boxed{\quad at\,(E_d/U_X)=0,\qquad
            |E_d/U_X|\le (at)^{b_3(X)}|H^4(X,\mathbb Z)_{\rm tors}|.\quad}   \tag{1}
$$
这里 $A=\mathbb Q/\mathbb Z$。特别对每个 $\ell\nmid at$，全部 $\ell$ 幂系数给出的 $\mathbb Q_\ell/\mathbb Z_\ell$ 支撑都从环境精确得到。若 $t=a=1$，便无素数例外。次数 $d$ 本身的素因子不属于自动排除之列。

## 1　避开 $d$ 的分母

取一张固定光滑 $D\in|L|$，$j:D\to X$。由第 94 份，$\alpha\in E_d$ 时 $j^*\alpha$ 有真支撑。Gysin 及 $\Lambda$ 的复合将其送入 $U_X$。确实 $j_*$ 使支撑余维至少为二，$\Lambda_*$ 最多减少一。由投影公式所得正是 $T=\Lambda_*(h\smile-)$ 作用于 $\alpha$。用辅助的一次截面，避免了把 $h$ 错换成 $dh$。

在 $V_X$ 上有自然正合列
$$
  0\to H^3(X,\mathbb Z)_{\rm f}\otimes\mathbb Q/\mathbb Z
               \to V_X\to H^4(X,\mathbb Z)_{\rm tors}\to0.
$$
$T-a$ 在左项为零，因为它在有理向量空间上已为零。故 $t(T-a)=0$ 在整个 $V_X$ 上成立。结合 $T(E_d)\subset U_X$ 证明第一个结论。

任何 $(\mathbb Q/\mathbb Z)^b$ 的商群的 $m$ 挠子群至多有 $m^b$ 个元素。取任意有限批 $m$ 挠元素并把各个原像同时放在一个共同分母的格中，其所生成的有限商至多需要 $b$ 个生成元，$m$ 挠子群基数至多 $m^b$。让有限批任意变化即得。将此用于 $V_X/U_X$ 中由左项贡献的部分，剩余部分为右项的商。得 (1)。

## 2　只看整同调零的 Chow 挠元

即便 $t>1$，若 $H^4(X,\mathbb Z)_{\rm tors}\to H^4(Y_d,\mathbb Z)$ 单射，则对同调为零的余维二 Chow 挠群只需排除 $a$ 的素因子。由[第 78 份](./78-complete-chow-sum.zh.md)所用 Bloch 映射，整同调零部分对应位于左侧周期群中的支撑类。若 $i_d^*\alpha$ 来自这一部分，则由 Bockstein 相容性和所给单射，$\alpha$ 位于原簇的左项。所以 $T\alpha=a\alpha$，即得。此处没有声称在 $H^4$ 的挠除子被截面杀掉时该论证仍然适用。

## 3　一些无须假设标准猜想的应用

若 $X$ 有整对角分解的倍数 $m$，可直接用第 94 份得到指数上界 $m$，不再需要 $\Lambda$ 或 $t$。例如对一份从 $Z^3\times\mathbb P^1$ 到 $X$ 的次数 $e$ 的支配有理映射，取其图解消。把 $\alpha$ 拉到 $Z\times\mathbb P^1$，只有 $H^3(Z,A)$ 槽可能在泛点有贡献，另一槽支撑于一点。取一张一般 $Z\times\{s\}$，它在 $X$ 中的像为一个三维真子簇。用第 94 份在充分大 $d$ 时检测该像，得 $H^3(Z,A)$ 槽在泛点为零。因有理映射的闭图在一般开部是真实态射，必要时在该开部限制后比较即可。最后取迹给 $e\alpha\in U_X$。多份次数互素的支配给精确相等。

结论 (1) 是对一批原簇的有限统一控制。没有将 $a,t$ 的可能非平凡因子用有理投影强行消去。
