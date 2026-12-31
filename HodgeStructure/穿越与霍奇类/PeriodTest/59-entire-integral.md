# 全部节点的平面差是整直接因子，射影空间模型的整个像恰是自由群

沿第 57 页。改用整系数，$\mathrm{CH}^n(T)_{\rm hom}$ 始终要求整 Betti 类为零，包括挠分量。约化中间雅可比定义为
$$
             J_{\rm red}=V_\mathbb C/(F^n V_\mathbb C+V_\mathbb Z),
 \qquad V_\mathbb Z=H^{m-1}(T,\mathbb Z)/i^*H^{m-1}(A,\mathbb Z).
$$
$V_\mathbb Z$ 在 $H^m(A,T;\mathbb Z)$ 中，故由整弱 Lefschetz 及泛系数定理知无挠。以下为第 54 至 58 页的几何后果，仍是手证。

**结论。** 令
$$
 P^\dagger=\{\mu\in H^m(M,\mathbb Z):
           d c_1(H)\mu=0,\quad\mu_\mathbb Q\text{ 是有理代数类}\},
$$
$P^{\rm cyc}$ 为其中有整代数代表的子群。则存在一个子群
$P^{\rm cyc}\subset L_T\subset P^\dagger$，使
$$
         \operatorname{im}\big(\operatorname{AJ}_{\rm red}:
                      \mathrm{CH}^n(T)_{\rm hom}\to J_{\rm red}\big)
                      \ \simeq\ L_T\oplus\mathbb Z^r .              \tag{1}
$$
每个 $\mathbb Z$ 的单位向量由第 57 页的实际平面差 $R_j$ 给出。它们在 $\mathrm{CH}^n(T)_{\rm hom}$ 及整 Griffiths 群中均为自由直和因子。**取 $M=\mathbb P^{2n}$，整个普通 Abel–Jacobi 像就是 $\mathbb Z^r$**，给出完整的整基，未再取有理化、饱和或模挠。$P^\dagger$ 若含有尚未证成整代数的类，本页没有把整个 $P^\dagger$ 装进实际像。

## 1　开部提升没有额外分母

对 $T$ 上的整同调零循环 $Z$，令 $C$ 包含其支撑及所有 $Q_j$，且 $C^\circ=C\setminus\bigcup Q_j$ 维数至多 $n-1$。取第 57 页开对上的有理霍奇提升。第 58 页说明它在全部相对整同调上值为整数，故按泛系数定理来自 $K^\circ_C(\mathbb Z)$。该群本身无挠。确实，$H_{m-1}(A^\circ,T^\circ)=0$，且
$H_{m-1}(T^\circ,T^\circ\setminus C^\circ)=0$ 由支撑维数及 Borel–Moore 对偶可见，所以 $H_{m-1}(A^\circ,T^\circ\setminus C^\circ)=0$。有理提升的整原像因而惟一。它的支撑分量是所给整基本类，因为顶维 Borel–Moore 同调自由。

第 57 页第 2 节中
$$
  H^{m-2}(E,\mathbb Z)\to K_C(\mathbb Z)
          \to K^\circ_C(\mathbb Z)\to0
$$
的首项在 $H^m(A,\mathbb Z)$ 中仍为直和项，同样得到惟一的整提升 $e_Z$，使其绝对投影为 $b^*\mu_Z$。它在复数上为霍奇向量。带支撑分量与 $\beta_Z$ 之差来自 $H^{m-2}(D,\mathbb Z)$，该群到 $H^m_C(T,\mathbb Z)$ 单射，因为 $H^{m-1}_{C^\circ}(T^\circ,\mathbb Z)=0$。故仍按整数有
$$
       s(e_Z)=\beta_Z-\sum_j t_j\beta_{R_j},\qquad
       \mu_Z\in P^\dagger,\quad t_j\in\mathbb Z.                     \tag{2}
$$
这里先把绝对支撑类向原簇推，得到 $d\,c_1(H)\mu_Z=0$，再用整 Gysin 单射 $H^m(T)\to H^{m+2}(A)$，及各例外直和项的自由性。没有把原簇的挠元预先约掉。若扩充支撑，惟一性使各系数相容，故 (2) 对循环相加为同态。

## 2　整读数的核恰为整系数表的核

按第 57 页式 (2) 相同的比较，约化 Abel–Jacobi 值为零，当且仅当 $\beta_Z$ 在 $K_C(\mathbb Z)$ 中有一份绝对投影**整为零**的提升，其复像属于 $F^n$。核查如下。$H^{m-1}_C(T,\mathbb Z)=0$，故
$$
   H^{m-1}(T\setminus C,\mathbb Z)/H^{m-1}(A,\mathbb Z)
            \hookrightarrow K_C(\mathbb Z)
$$
的像正好是绝对投影为零的核，第一项中的商按限制像理解。一个支撑整基本类的整提升和复 $F^n$ 提升之间的差在 $V_\mathbb C$ 中计算，约化读数为零恰可减去一份 $V_\mathbb Z$ 后进入 $F^n$。这里复数上的滤过严格性来自混合霍奇结构。支撑由原实际支撑扩到 $C$ 不改变该读数。

若 $\operatorname{AJ}_{\rm red}(Z)=0$，取这样的提升 $\tilde e$。其在开对上的像与第一节的整提升相同。理由是二者之差来自开部无支撑相对群，复像属于 $F^n$。该群权在 $m-1,m$ 之中，或直接由 $H^{m-1}(T^\circ)$ 的除子精确列看上界，故实有理且在 $F^n$ 中的差为霍奇类，按第 57 页为零。开对群无挠，于是整为零。$\tilde e$ 的绝对投影为零，已是第 1 节指定的直和分裂的代表。故 $\mu_Z=0$ 且所有 $t_j=0$。反之，当这些系数都为零时，$e_Z$ 本身就是所需提升。因此实际读数群按 (2) 同构到 $P^\dagger\oplus\mathbb Z^r$ 的一个子群。

## 3　真实循环提供每一份单独的整数

$Z=R_j$ 时，开部支撑为空，整提升是零，故系数为 $(0,\mathbf e_j)$。每个 $R_j$ 的整同调为零已经由第 57 页第 2 节得到。因此 (2) 的像包含整个第二项，分解为该项与一个 $L_T$ 的直和。若 $\mu\in P^{\rm cyc}$，在 $M$ 上移动整代表避开有限节点并同 $Y$ 适当相交。它在 $T$ 上给整同调零限制，其实际支撑类的提升给系数 $(\mu,0)$。故有 (1) 的两侧包含。

最后 $P^\dagger\oplus\mathbb Z^r$ 有限生成，而代数等价于零的整 Chow 子群可除，故所有这些系数在该子群上为零。于是把循环送到 $(t_j)_j$ 的映射同时在整 Griffiths 群上定义，$R_j$ 的组合给截面。对于射影空间 $P^\dagger=0$，且 $H^{m-1}(A)=0$，故所得正是普通整 Abel–Jacobi 像的全部。
