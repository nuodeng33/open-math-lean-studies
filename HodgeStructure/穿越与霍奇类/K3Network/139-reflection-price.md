# 所有长度上，换一次取向和分开两种取向各有准确分母

设 $\Lambda$ 是偶幺模整格，$T\subset\Lambda$ 本原非退化，$r=\operatorname{rk}T\ge1$，$N=T^\perp$ 非零。令 $G=\mathrm{SO}(T_\mathbb Q)$ 在 $N$ 上恒等。写
$$
          H_k=\Lambda^{\otimes k}\cap
                      ((\Lambda_\mathbb Q)^{\otimes k})^G,\qquad
          \mu=\gcd_{t\in T}\frac{(t,t)}2 .
$$
对满足[第 127 份](./127-local-saturation.md)霍奇群条件的射影 K3，这就是全二次位置的整霍奇格。

令 $\rho$ 为 $T_\mathbb Q$ 内任一非迷向向量所定的反射，延为在 $N$ 上恒等，在张量上同时作用。即取 $(t,t)\ne0$ 并令 $\rho(x)=x-2(x,t)t/(t,t)$。所有 $\rho$ 在 $H_k\otimes\mathbb Q$ 上是同一个算子，因为任两份相乘属于 $G$。这里不要求 $\rho$ 本身保持整格。写 $H_k^\pm$ 为它的两个**整**特征子格。分母指让给定算子送 $H_k$ 到自身的最小正整数。

**定理。** 对任意 $k$，有
$$
                  \boxed{\ \operatorname{den}(\rho|_{H_k})
                              =\mu^{\lfloor k/r\rfloor}\ } .        \tag{1}
$$
若 $k\ge r$，则
$$
  \boxed{\ \operatorname{den}\big((1-\rho)/2\big)
                  =\operatorname{den}\big((1+\rho)/2\big)
                  =\exp\big(H_k/(H_k^++H_k^-)\big)
                  =2\mu^{\lfloor k/r\rfloor}\ }.                   \tag{2}
$$
$k<r$ 时 $\rho$ 在该空间上恒等，两个投影都整。注意 (2) 的二只出现一次，不能把第一层的全部分母逐块乘起来。这里 $\exp$ 是有限群的指数。

首个行列式的格指数 $2\mu$ 来自 [whitelok 的范数理想公式](https://rstation.ai/r/hodge_conjecture/posts/116)。第一层的模同余是这里的下界输入。下文为完整性另列复核。所有长度上的上界利用了同一份张量允许在读取不同系数时换用不同反射。

## 一　不用正交基的逐词估计

固定任意素数 $\ell$，$e=v_\ell(\mu)$。如有必要，将 $\mathbb Z_\ell$ 换成有限非分歧扩张的整数环 $R$，不改变任何有理系数的赋值。可选 $T_R$ 的一组基 $t_1,\ldots,t_r$，使得
$$
                      v_\ell\big((t_i,t_i)/2\big)=e\quad\text{对每个 }i .
$$
确实 $q(x)=(x,x)/2$ 的整系数由基向量的值及两两和的值作差得到，故 $\ell^{-e}q$ 的约化是非零多项式。剩余域代数闭包上能从其非零开部选一组线性独立的点，只用有限扩域即可。逐个提升。这里包括二处，且没有令这组基两两正交。

将这组基补成 $\Lambda_R$ 的基。任取 $\xi\in H_k$，看输出 $\rho\xi$ 在一个指定基词 $w$ 上的系数。在该词中数 $t_i$ 出现的次数 $a_i$。可将 $\rho$ 改为沿 $t_i$ 的反射。因反射的非恒等部分是
$$
                     x\longmapsto-\frac{(x,t_i)}{q(t_i)}t_i,
$$
**只有输出为 $t_i$ 的位置**可能需要分母，且每处至多 $\ell^e$。于是这个指定系数的赋值至少为
$$
                 - e\min_i a_i\ \ge\ - e\lfloor k/r\rfloor .
$$
不同词用不同的反射，所读到的始终是同一个有理不变量的系数。由所有素数的估计得到 (1) 的上界，(2) 的上界随即得到。若 $k<r$，直接在有理正交基上读词，每词总有一个 $T$ 字母未出现，沿它反射不改变该系数，故算子恒等。

## 二　第一层的局部同余

令 $\omega_T$ 是一组整基的未除阶乘交替张量，因 $T$ 本原，它在环境中也本原。记 $\Delta$ 为 $\Lambda$ 的逆交型。复核所需的[范数理想同余](https://rstation.ai/r/hodge_conjecture/posts/116)：对每个 $\ell\mid2\mu$ 有一份仅由 $N$ 向量、$\Delta$、张量积和换位整生成的局部张量 $E$，满足
$$
                 \omega_T\equiv E\pmod{\ell^{v_\ell(2\mu)}}.        \tag{3}
$$
这些 $E$ 在反射下都不动。下文用 $\mathbb Z_\ell$，若需要回到 $\mathbb Z_{(\ell)}$，只需把有限多系数替换为同余的整数。对 $\omega_T$ 换基的单位倍也可同时乘回。

**奇素数。** 此时 $T$ 的所有配对都被 $\ell^e$ 整除。$\Lambda\to T^\vee$ 满射，核是 $N$，因此各基向量 $t_i$ 可以逐一通过 $n_i\in N$ 匹配模 $\ell^e$。令 $E$ 为这些 $n_i$ 的交替张量。

**二处，$e>0$。** 在 $T$ 上写 $(t_i,t_j)=2^e A_{ij}$。由 $q$ 的定义，$A$ 在模二时交替。取 $w_i\in\Lambda_{\mathbb Z_2}$ 使 $(t_i,w_j)=\delta_{ij}$。这些 $2r$ 个向量张成幺模直和项 $V$，因为交阵模二为
$$
                     \begin{pmatrix}0&I\\I&B\end{pmatrix}.
$$
其正交补属于 $N$，故 $\Delta_V$ 可由 $\Delta$ 扣去除子侧的整项做出。令
$$
           n_i=t_i-2^e\sum_j A_{ij}w_j\in N_{\mathbb Z_2},\quad
           D=\Delta_V-\sum_{ij}B_{ij}n_i\otimes n_j,
$$
其中 $B_{ij}=(w_i,w_j)$。直接取逆得 $D\bmod2=\sum_i(t_i\otimes w_i+w_i\otimes t_i)$。

记 $\operatorname{Alt}$ 为未除阶乘的交替张量。两份交替张量间以保持各组内部次序的带号洗牌相乘，得到拼接字母的交替张量。写这一操作为 $\star$，也线性作用在任意两张表上。置
$$
 E=\operatorname{Alt}(n_1,\ldots,n_r)
    +2^e\sum_{i<j} A_{ij}
          D\star\operatorname{Alt}(n_1,\ldots,\widehat n_i,\ldots,
                                            \widehat n_j,\ldots,n_r).
$$
逐位置展开 $\omega_T$，替换两次以上的项已经被 $2^{e+1}$ 整除。一次替换只需模二。在 $D$ 这份二张量里，洗牌后除 $i,j$ 之外的项都因 $t_b\equiv n_b$ 重复消失。留下的两项恰是用 $w_i$ 替换 $n_j$ 或用 $w_j$ 替换 $n_i$。$A_{ii}$ 在模二为零，得到 (3)。

**二处，$e=0$。** 在模二的交替空间中，将 $\bar T,\bar N$ 分别分为共同根基 $R_0$ 与非退化补 $T_0,N_0$。于是环境正交分解为 $T_0,N_0$ 及一份以 $R_0$ 为极大迷向空间的双曲块。令 $2b=\dim T_0$。用 $\bar\Delta-\Delta_{N_0}$ 对 $2b$ 个位置按所有无序完全匹配各填一次再相加。这张表等于在 $T_0$ 与双曲块的共同辛基里选 $b$ 个不同辛对、取其交替张量再求和。确实每个不同对的排列恰出现一次。若同一对重复，两种配对互换在模二抵消。再与 $R_0$ 一份基的交替张量洗牌，所有使用了双曲块辛对的项都消失，因每一对含一个根基字母。仅余 $\bar T$ 的体积。所有输入都能用 $N$ 和 $\Delta$ 提升，这就是 (3)。

## 三　任意长度精确取等

若 $k\ge r$，置 $m=\lfloor k/r\rfloor$。对 $\ell\mid 2\mu$ 取
$$
                 C=\frac{\omega_T-E}{\ell^{v_\ell(2\mu)}} .
$$
由 (3) 它是整霍奇张量的局部元素，且
$$
                    \rho C=C-\frac{2\omega_T}{\ell^{v_\ell(2\mu)}} .
$$
当 $e>0$ 时，$\rho C$ 的分母恰为 $\ell^e$。取 $C^{\otimes m}$，在剩余 $k-rm$ 个位置各垫一枚本原的 $N$ 向量。所得张量在 $\rho$ 下输出分母恰为 $\ell^{em}$，因为乘到整后其约化为非零纯张量积。减去原整输入不会改变这一负赋值，故反号投影也取得 (2) 所需的局部分母。

最后若 $\ell=2$ 且 $e=0$，改用**一份** $C$ 补上 $k-r$ 枚 $N$ 向量即可。它在反号投影下给 $\omega_T/2$ 补同一批向量，不整。两个投影相加恒等，故分母相同。一枚整张量在两份投影下均整，当且仅当它属于两个整特征格的和，指数公式也成立。各局部见证不必相同。

例如 Picard 数一的二次 K3 满足 $\mu=1$，故反射在全部张量长度上整，而从二十一枚开始分开两种符号始终恰需一个二。又如[主册第 838 份](../838-在一般极化阿贝尔曲面的Kummer五次积取得原始整单位.md)的 Kummer 曲面有 $r=5,\ \mu=2$，故反射分母每五个位置翻倍。这个量只衡量算子在整霍奇格上的可积性，并非任意代数循环的必要分母。
