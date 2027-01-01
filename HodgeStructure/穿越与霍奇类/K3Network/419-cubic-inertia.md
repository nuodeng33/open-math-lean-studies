# 一个别处的分歧排掉所有有限扩域后的不变线

沿 [417](./417-cubic-trace.md)、[418](./418-cubic-sieve.md)。本页证明每个 $U_d$ 的二进三维分量 $V_\chi$ 在任何有限扩域后仍绝对不可约。还将分开不同的系数共轭。这里不调用新的周期预印本。

## 一　判别式必须真有分歧

按 418 同表取 $q$。有
$$
         q\equiv-1\bmod d,\quad q\nmid6dp,\qquad q\nmid N(A).
$$
对 $h(X)=X^3-AX^2+BX-C$ 计算判别式 $\Delta$。在 [脚本](./cube-tate.py) 中不作数域除法，直接用
$$
 \begin{split}
 \bar A^2\Delta={}&(A^2B^2-4B^3)\bar A^2
            -4p^4 A^3B\bar A-27p^8B^2+18p^4 AB^2\bar A.
 \end{split}
$$
各行 $N(\bar A^2\Delta)/q^2$ 都是整数，在模 $q$ 下按 418 行序分别为
$$
                  21,\ 11340,\ 2,\ 128077,\ 16330,\ 34,\ 44,\ 3383,\ 32.
$$
因此 $v_q(N(\Delta))=2$。由于 $q$ 在 $E$ 上各位置的剩余次数均为二，必有一处 $\mathfrak q\mid q$ 在其中 $v_{\mathfrak q}(\Delta)=1$。这里各处至少整，因为 $\bar A$ 是各处单位。

故对每一枚根 $\alpha$，三次域 $E(\alpha)$ 在 $\mathfrak q$ 必有分歧。确实该素位的根为整，幂基判别式与整数环判别式相差局部指数平方。前者赋值为一，后者亦为一。按 418 式 (2)，$\alpha$ 的**任何正整数幂**与 $E$ 合成的域仍在 $q$ 上有分歧。对多项式取任意系数共轭，结论仍是某处 $q$ 分歧，不要求所有分量都用同一枚 $\mathfrak q$。

## 二　稳定线只会给出不分歧的值域

取 $U_d$ 在数域 $E$ 上的二进 Galois 像的 Zariski 闭包 $G$，取 $K/E$ 为使像落入 $G^\circ$ 的分量群核的固定域。它有限，因分量群有限且核闭。$K/\mathbf Q$ 的正规闭包 $K'$ 在 $q$ 无分歧，因 $E/\mathbf Q$ 在 $q$ 无分歧，且 417 第二节排除了 $q$ 上**每一处**惯性对整个表示的作用，因此亦排除它们在此有限商上及所有共轭域里的作用。不能在这里任意扩大 $K$。

若某个三维成分在有限扩域后可约，则 $G^\circ$ 已保持其一条线或一个余维一平面，因为有限指数子群的代数闭包包含原来的连通分支。在 $K$ 上即得到一维子表示或商表示。线或平面可取定义在有限二进系数域中，因为在 $\overline{\mathbf Q}_2$ 中取有限个坐标即可。记相应一维特征为 $\psi$。

该特征在二上各处为 Hodge–Tate。确实 417 的比较箭头通过 $X_d$ 的一份光滑射影紧化的上同调，故 $U_d$ 是该射影上同调的子商，直接应用 [Faltings 定理](https://www.math.u-bordeaux.fr/~dbenoua/Documents/p-adic-Hodge-final.pdf#page=93) 及 Hodge–Tate 表示对子商的封闭性。有限系数扩张后再按 $\mathbf Q_2$ 看也只是有限直和的子商。每个局部的一维特征作为有限扩域系数的标量乘法，惯性限制半单。因此可用 [Tate 局部代数性，Serre 第三章 §1.2](https://www.math.mcgill.ca/darmon/courses/18-19/gs/serre-mcgill.pdf)，在二上各处的充分小单位子群，局部互反后 $\psi$ 是各嵌入的整数幂乘积。

取 $\mathfrak p\mid p$ 在 $K$ 中的一处。按 417，$\psi$ 在此处无分歧，其几何 Frobenius 值是某个 $\alpha$ 的正整数幂。下证该值本身再取某个正整数幂后属于 $K'$。先固定 $\overline{\mathbf Q}\to\overline{\mathbf Q}_2$，以下按此识别。

除二上的位置外，所有分歧素位处单位群有开子群被 $\psi$ 消去，因为取值于有限二进扩域的单位群，且当地剩余特征不为二。取模包含上述各处所需的同余阶、二上各处使局部代数式成立的同余阶和全部实位，不含 $\mathfrak p$。由有限射线类群，某次 $\mathfrak p^m=(u)$，$u$ 满足这些同余且全正。全局互反律应用到对角嵌入各完备化的 $u$，除 $\mathfrak p$ 与二上位置以外贡献皆为一。故
$$
                   \psi(\operatorname{Frob}_{\mathfrak p})^m
                        =\prod_{\sigma:K\hookrightarrow\overline{\mathbf Q}_2}
                                              \sigma(u)^{n_\sigma}
                           \in K'
$$
对某批整数 $n_\sigma$ 成立；互反方向只影响指数符号。与第一节冲突。故三维成分在任一有限扩域后都绝对不可约。

## 三　没有共轭的隐藏重数

若同一 $d$ 的两个不同本原角色成分在某有限扩域后等价，则先在上面的 $K/E$ 上等价，因为它们对 $G^\circ$ 已等价。取平行交织，其空间一维。因 $\operatorname{Gal}(\overline E/K)$ 正规，整个 $\operatorname{Gal}(\overline E/E)$ 保持该交织线，故两成分在 $E$ 上只差一维特征。于是 $p$ 上的
$$
               \frac{(\operatorname{tr}F)^3}{\det F}
                =\frac{A^3\bar A}{p^4B}
$$
对这两个成分必相等，此处 $F$ 是同一个所选 Frobenius。改变本原角色就是对右侧作相应的系数嵌入。然而 [脚本](./cube-tate.py) 对 418 表所列素数 $k\equiv1\bmod d$ 已将 $A^3\bar A/B$ 的全部 $\varphi(d)$ 枚系数共轭在同一素位约化，各分母皆单位，且各值两两不同。故任何两份均不等价。

特别 $U_d$ 任一非零**有理 Betti 行**在任何有限扩域后的二进轨道都张满对偶。因为它在每枚本原系数嵌入上均非零，而这些不可约分量两两不等价。先在代数闭系数上看，再按维数降回。后一步对 $U_d^\vee$ 同样成立。
