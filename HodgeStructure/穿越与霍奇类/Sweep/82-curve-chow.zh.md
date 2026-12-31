# 曲线乘积中全部余维二 Chow 挠输入

取任意光滑连通复射影簇 $X$，$C$ 满足[第 79 份](./79-curve-coniveau.zh.md)的结论。则抽象群同构为
$$
\begin{aligned}
 \mathrm{CH}^2(X\times C)_{\rm tors}
   \simeq{}& \mathrm{CH}^2(X)_{\rm tors}
           \oplus \operatorname{Pic}(X)_{\rm tors}\\
           &{}\oplus \bigl(\operatorname{NS}(X)
                       \otimes\operatorname{Pic}^0(C)_{\rm tors}\bigr).
\end{aligned}                                                       \tag{1}
$$
这里先固定复系数 Tate 周期，只作群的识别。证明不依赖在不完整 Chow 群上的假定 Künneth 分解。

按 [Alexandrou–Schreieder 定理 1.1、引理 4.5](https://doi.org/10.1017/fms.2023.51)及[第 78 份](./78-complete-chow-sum.zh.md)中的比较，将左边化为 $N^1H^3(X\times C,\mathbb Q/\mathbb Z(2))$。第 79 份的第一项恰为 $X$ 自身的同一群，第三项是 $H^1(X,\mathbb Q/\mathbb Z(1))$，由一条线丛的 Kummer 解释即全部 Picard 挠部。

中间项用
$$
           N^1 H^2(X,\mathbb Q/\mathbb Z(1))
                           =\operatorname{NS}(X)\otimes\mathbb Q/\mathbb Z .
$$
因为余维一支撑的二次带支撑群由其除子分量生成，有限系数时就是整除子类的模数像。具体每个 $m$ 通过 Kummer 列将 $\operatorname{Pic}(X)/m$ 单射到 $H^2(X,\mathbb Z/m(1))$，而对应像由上述支撑描述恰给全部 $N^1$。由 $\operatorname{Pic}^0(X)$ 可除，左侧的源商可改为 $\operatorname{NS}(X)/m$。取所有模数的直极限，群单射仍保持，支撑条件也可在极限中逐份检验。再乘曲线的整一次自由格，得到 (1) 的最后一项。特别地 $\operatorname{NS}(X)$ 的挠部在这个张量积中没有贡献。此处只计算整 Chow 挠群，模代数等价后保留的同调零挠群另由[第 81 份](./81-curve-saturation.zh.md)给出。
