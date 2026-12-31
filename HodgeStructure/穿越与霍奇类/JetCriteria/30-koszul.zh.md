# 低总次数的消去方程直接杀掉普通读数

**独立引理。** 记 $T=2B$，$i:B\hookrightarrow T$，$n=\dim X=2p\ge4$，$L=\mathcal O_X(1)$，$B\in|L^d|$ 光滑。$F$ 为 $T$ 上具有有限局部自由分辨的相干层。若存在若干方程
$$
 g_j\in H^0(X,L^{e_j}),\quad e_j>0,
 \quad g_j F=0,\qquad
 \dim V_X(g_1,\ldots,g_a)\le p-1 ,
$$
则在 $d-\sum_j e_j$ 充分大时
$$
 \boxed{\quad j_B([F])=0.\quad}
 \tag{1}
$$
充分大的下界只依赖 $X,L$。方程无需组成正则序列。把 $g_j F=0$ 换成各 $g_j$ 在 $Li^*F$ 上的乘法为零态射，证明仍成立。这里的零态射是在导出范畴中，不能只看各上同调层的集合支撑。

## 1　普通读数确实是一份迹

取 $T$ 上的有限向量丛分辨 $E^\bullet$，$P=i^*E^\bullet$ 代表 $Li^*F$。由于 $\Omega^1_T|_B=\Omega_X^1|_B$，对 $E^\bullet$ 逐项取一阶主部短正合列，再逐项拉回到 $B$，得到
$$
 0\to P\otimes\Omega_X^1|_B\to i^*\mathcal P^1_T(E^\bullet)\to P\to0.
$$
右端各项局部自由，故取纤维仍正合。连接给 $a:P\to P\otimes\Omega_X^1|_B[1]$。将 $a$ 连乘 $p$ 次并作楔积，得
$$
 u:P\longrightarrow P\otimes\Omega_X^p|_B[p].
$$
按常用的 Atiyah 类规范，$\operatorname{Tr}(u)/p!$ 是 $\operatorname{ch}_p([F])$ 的普通微分读数在 $B$ 上的像。即便主部约定取反，固定符号不影响 (1)。

可直接核对迹的可加性。取仿射开覆盖并在每个开集上逐项分裂主部列。连接由两种分量表示，一种是相邻开集分裂之差，Čech 次数一、内部次数零；另一种是与复形微分的交换差，Čech 次数零、内部次数一。取 $p$ 次乘积的超迹时只有内部次数零的项保留，正是各向量丛的普通 Atiyah 幂迹交错和。对单个向量丛的公式可先在 Grassmann 簇和射影空间乘积上的通用丛使用，再利用大扭转和自然性拉回，参看 [Căldăraru 第 4 节](https://arxiv.org/pdf/math/0308080#page=12)。因而本步不需要在奇异 $T$ 上假定光滑 HKR 同构。

## 2　核对方向，单位通过 Koszul 复形

令 $K$ 是 $X$ 上各个 $[\mathcal O_X(-e_j)\xrightarrow{g_j}\mathcal O_X]$ 的张量积，次数取 $[-a,0]$。记 $K_B$ 为逐项限制，$\iota:\mathcal O_B\to K_B$ 为零次项的包含。由于各 $g_j$ 在 $F$ 上为零，拉回后
$P(-e_j)\xrightarrow{g_j}P$ 在导出范畴中为零。每个对应锥的自然映射 $P\to P\otimes K_{B,j}$ 都有左逆。逐次张量并复合，得到
$$
 v:P\otimes K_B\to P,\qquad v(1\otimes\iota)=1_P .
$$
因此 $u$ 的迹通过 $K_B$ 因子分解。确切地，取
$$
 K_B\xrightarrow{\mathrm{coev}\otimes1}
 P^\vee\otimes P\otimes K_B\xrightarrow{1\otimes v}
 P^\vee\otimes P\xrightarrow{1\otimes u}
 P^\vee\otimes P\otimes\Omega_X^p|_B[p]
 \xrightarrow{\mathrm{ev}}\Omega_X^p|_B[p].
$$
前接 $\iota$ 即 $\operatorname{Tr}(u)$。此处用带符号的对称张量规范。

## 3　该态射群本身为零

因 $B$ 光滑射影维数 $2p-1$，取 Serre 对偶得到
$$
 \operatorname{Hom}(K_B,\Omega_X^p|_B[p])^\vee
 \simeq
 \mathbb H^{p-1}(B,K_B\otimes\Omega_X^p(d)|_B).
$$
使用了 $\Omega_X^{p\,\vee}\otimes\omega_X=\Omega_X^p$ 及伴随公式。此处 $K_B$ 是 Koszul 复形，典范线丛另记 $\omega_B$。

对 $K\otimes\Omega_X^p(d)$ 取截面限制三角。其不带扭转的核复形 $K\otimes\Omega_X^p$ 在第 $p$ 次超上同调为零，因为各上同调层均在非正次数且支集维数至多 $p-1$。带扭转复形在第 $p-1$ 次为零，因为每一项的扭转至少为 $d-\sum e_j$，故由 Serre 消失只剩非正总次数，而 $p-1>0$。于是显示的态射群为零，迹为零。环境普通微分的限制同构给 (1)。
