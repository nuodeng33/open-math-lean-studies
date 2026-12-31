# 第一项高中次整除的挠修正可集中在一份同调类上

令 $P=\mathbb P^{2j}$，$M=2j\ge4$，$Y$ 为 $P$ 中很一般充分高次 $d$ 超曲面，取[第 87 份](./87-proper-parameter.zh.md)的任一份有限标记 $T$ 和紧化 $\bar D$。记
$$
       \lambda=[Y_t\cap\mathbb P^{j+1}]\in H_M(Y_t,\mathbb Z),\qquad
       e=[\mathbb P^j]\in H_M(P,\mathbb Z).
$$
则 $i_*\lambda=d e$。令 $s:Y_t\to\bar D$ 为包含。由[第 90 份](./90-marked-homology.zh.md)取消掉有理边界的整提升 $\widetilde e$。有
$$
               \delta_T=s_*\lambda-d\widetilde e
                         \in H_M(\bar D,\mathbb Z)_{\rm tors}.       \tag{1}
$$
它模去 $d$ 倍该挠群后的坐标与消边界提升的选取无关。这里的记号仍依赖所取紧化。

的确，对任一 $z\in H^M(\bar D,\mathbb Q)$，由 Nori 同构得 $z|_D=f^*a$，其中 $a$ 为最低权并可延伸至 $\bar A$。故 $z$ 对 $s_*\lambda$ 与 $d\widetilde e$ 的读数一样。由有理配对的非退化得 (1)。若选另外一份提升，它和 $\widetilde e$ 的差按同一测试也是挠元，故 $\delta_T$ 的指定剩余类不变。

对任意固定光滑射影 $X$ 及 $X\times\bar D$ 上的任意整上同调类 $u\in H^{M+q}(X\times\bar D,\mathbb Z)$，在 $X\times Y_t$ 的 $H^M(Y_t)$ 坐标有
$$
                    a_j=d(u/\widetilde e)+u/\delta_T
                               \quad\text{于 }H^q(X,\mathbb Z).      \tag{2}
$$
因为 $\lambda$ 与高中次生成元 $\eta_j$ 整配对为一，故 $a_j=u/s_*\lambda$，直接按整 slant product 计算即可。这个等式保留全部挠坐标。任意一份实际代数循环铺开后，可用它的闭包类作 $u$。

由此，第一项高中次在 $X$ 上的挠分母只由一份共同的 $\delta_T$ 通过对应各自的 slant product 读出。若 $\gcd(d,\exp H_M(\bar D)_{\rm tors})=1$，或该坐标本身在 $dH_M(\bar D)_{\rm tors}$ 中，就对同一份紧化上的**所有**整输入得到 $d$ 整除。这仍没有证明一般的 $\delta_T$ 总被 $d$ 整除；即使某一份 $\delta_T$ 非零，也必须另证能由实际代数对应在非整除坐标中检出它。
