# 同一开补上的两种精度恰好相差多少

**整格手证。** 本页在皮卡数一、超越自同态域为 $\mathbb Q$ 的 K3 上计算两张商群中的实际直和因子。结果包括一个与行列式代数性真假无关的否定。第 504 份的三面构造若改用[纯二阶对角线](./03-odd-surfaces.md)，就**绝不可能**把模二输入直接写成开补上的代数循环模二类。先取整连接再用可除系数检验保留了另外一种可能性。

## 一　定义两张商表

沿用第 83 份。$m=21$，$X=S^m$，$h=e+d f$ 是原始丰沛极化，$e,f$ 为双曲基，$g=h^2=2d$，$z=e-d f$。记
$$
 H^2(S,\mathbb Z)=\langle e,f\rangle\perp W,\qquad
 V=h^\perp=\mathbb Z z\perp W,\qquad
 W=U_{\rm hyp}^2\perp E_8(-1)^2 .
$$
取 $W$ 整基 $w_1,\ldots,w_{20}$，选符号使 $D=\operatorname{Alt}(z,w_1,\ldots,w_{20})$ 为第 83 份的一份行列式取向。其普通项 $P$ 是一个 $h$ 和其余位置十个纯二阶对角 $G=\Delta-p1-1p$ 的全部无符号和，$E=(D+P)/2$，$p$ 表示一个点。设
$$
  \nu=\operatorname{Alt}(f,w_1,\ldots,w_{20}),\qquad
  \alpha=\operatorname{Alt}(1,w_1,\ldots,w_{20}),\qquad
  H=\sum_i h_i .
$$
取光滑 $Y\in|H|$，令 $j:U=X\setminus Y\hookrightarrow X$，不再删点。以下整计算用 $Y$ 的类恰好为 $H$。定义
$$
 B=H^{42}(U,\mathbb Z),\quad
 \mathcal A=j^*\operatorname{cl}\mathrm{CH}^{21}(X)
              =\operatorname{cl}\mathrm{CH}^{21}(U),\quad
 Q=B/\mathcal A,\quad Q'=B/(\mathcal A+B_{\rm tors}).
$$
第二个等式用循环闭包。$Q'$ 只模掉原上同调的挠，尚未把代数像作饱和。以下总把阶数无穷记作零。

令 $I$ 为完整 $X$ 上的整代数类，投到所有槽二次以后，在第 83 份整霍奇基中 $E$ 系数的理想非负生成元。全体 $D$ 的整代数倍数的理想生成元记作 $I_D$。全二次投影由整代数对应 $G^{\boxtimes21}$ 给出。其余基元都是普通整代数项，因此
$$
                I_D=I/\gcd(2,I).
$$
理由是 $nD=2nE-nP$，而 $IE$ 本身可用带号整循环表示。$I=0$ 时两者都等于零，对应行列式非有理代数。

**定理。** $j^*\nu$ 生成的循环子群在两个商群中都是直和因子，阶数分别为
$$
 \boxed{\qquad  Q:\ \operatorname{lcm}(g,d I)=g I_D,
                \qquad Q':\ d I. \qquad}                       \tag{1}
$$
换言之，给定任意整数 $a$ 和正整数 $N$，$a\,j^*\nu$ 在两张商表内能被 $N$ 整除，当且仅当分别有
$$
             \gcd(N,g I_D)\mid a,\qquad \gcd(N,d I)\mid a.       \tag{2}
$$
$Q$ 的条件正是模 $N$ 的普通代数循环类检验。$Q'$ 保留了可除系数读数已经失去的部分整指数信息。

## 二　精确上界与一份消失在可除系数中的二挠

有整式
$$
                         H\alpha=D+g\nu.                         \tag{3}
$$
因为 $H$ 在 $U$ 平凡，$Q$ 中 $g I_D$ 消去目标。为算 $Q'$，在 $X$ 定义三份普通代数表。每一项其余位置全部用 $G$ 完美匹配，取全部不同的放法，每份放法只数一次。
$$
             B_0:\ 1,\qquad B_1:\ p,1,1,\qquad
             B_2:\ p,p,1,1,h .
$$
相同记号的两个位置无序。记 $R$ 为指定 $p,1,h$ 后其余全部 $G$ 匹配的和。有
$$
                H B_0=P+R,\qquad H B_1=R+2 B_2.                 \tag{4}
$$
确实 $(h_i+h_j)G_{ij}=h_i p_j+p_i h_j$。$B_1$ 中两个单位之一乘 $h$ 给 $R$，匹配边乘 $h$ 后两枚点类中任一可作为原来的点，给 $2B_2$。联立 (3)、(4) 得到
$$
       2(E+d\nu-B_2)=H(\alpha+B_0-B_1).
$$
记 $\Pi=j^*(E+d\nu-B_2)$。它是二挠，故在 $Q'$ 中 $d I$ 消去目标。下文还会证明 $\Pi$ 的阶恰为二，即使先模掉全部完整射影整霍奇类的限制仍成立。

## 三　第一份整读数

用有序输入 $(z,w_1,\ldots,w_{20})$ 在 $X$ 上配对，调总符号使 $\lambda(\nu)=1$。由 $V\perp h$，该周期能从 $U$ 整提升，见[前篇第三节](./03-odd-surfaces.md)。固定一份提升后，配对定义 $B\to\mathbb Z$。它消掉 $B_{\rm tors}$。普通类只要在所有位置取本原输入就消失，故 $\lambda(E)=-d$，$\lambda(\mathcal A)=d I\mathbb Z$。这给出 $Q'$ 及 $Q$ 到 $\mathbb Z/(d I)$ 的同态，目标均送至一。若 $I=0$，靶就是 $\mathbb Z$，已经足够证明 (1)。若 $I\ne0$，它证明 $Q'$ 中所说的直和断言，但在 $I$ 为奇数时对 $Q$ 少了一个二。

## 四　第二份读数来自一个整等距变换

先说明在开集上如何读整上同调。弱 Lefschetz 和 Gysin 给出
$$
   0\longrightarrow L:=H^{42}(X,\mathbb Z)/H H^{40}(X,\mathbb Z)
     \longrightarrow B\longrightarrow H^{41}(Y,\mathbb Z).
$$
右端无挠，因为 $H_{40}(Y)\simeq H_{40}(X)$ 无挠。于是 $L$ 在 $B$ 中是直和因子。下述同态先在 $L$ 定义，再任选分裂延拓到 $B$，不要求此分裂保霍奇结构。

取 $w_1=u,w_2=w$ 为 $W$ 中一对双曲基，其余十八个基向量在该双曲面的正交补。定义整等距变换 $\sigma$
$$
  u\mapsto u,\quad w\mapsto w+z+d u,\quad
  f\mapsto f-u,\quad e\mapsto e+d u ,
$$
其余基向量不动。因此 $h$ 固定，$z\mapsto z+g u$。直接核对得其限制属于 $\mathrm{SO}(V_\mathbb Q)$。在每个 $H^0,H^4$ 上作恒等，在每个 $H^2$ 上作此变换，得到整环自同构。它固定 $H$，故保持商 $L$，并且由霍奇群条件固定每一个有理霍奇类。这里没有使用代数自同构或变换本身的代数性。

将位置 $3,\ldots,21$ 分别取 $W$ 分量中的 $u,w_3,\ldots,w_{20}$ 的系数，第一、第二位置仅留
$$
         K=\mathbb Z\,1\oplus\mathbb Z h\oplus\mathbb Z f
                                                        \oplus\mathbb Z p.
$$
记该投影为 $\pi$。因乘 $h$ 不能产生 $W$ 分量，且 $hW=0$，它将 $H H^{40}(X)$ 送进 $(h_1+h_2)(K^{\otimes2})^2$。由 (3) 与 $\sigma D=D$，有
$$
              \pi((\sigma-1)\nu)=\pm(f\otimes h-h\otimes f).
$$
事实上，$\sigma\alpha-\alpha$ 仅把 $w$ 换成 $z$，带 $u$ 的额外项有重复位置而消失。因此投影后得到 $\pm(1\otimes z-z\otimes1)$。再乘 $h_1+h_2$ 并约去 $g$ 即得上式。

在 $(K^{\otimes2})^4$ 上取整系数读数
$$
 \psi(f\otimes h)=1,\qquad
 \psi(p\otimes1)=-1,\qquad \psi(\text{其余标准基元})=0.
$$
它在由 $h\otimes1,1\otimes h,f\otimes1,1\otimes f$ 经 $h_1+h_2$ 得到的四列上分别取 $-g,0,0,0$。由此，调整符号后，
$$
                 \psi\pi(\sigma-1):L\longrightarrow\mathbb Z/g
$$
良定义，消去所有完整射影整霍奇类的限制，且在 $\nu$ 上取一。它延到 $B$ 后给 $Q\to\mathbb Z/g$。于是 $\Pi$ 被送到 $d\bmod 2d$，证明第二节的精确二挠结论。

合并两份读数，对每个素数选指数较高的靶再用中国剩余定理，就有 $Q\to\mathbb Z/\operatorname{lcm}(g,d I)$ 把目标送一。与第二节的消去式合用得到 (1) 和 (2)。甚至把 $Q$ 的代数部分扩大为所有射影整霍奇类的限制，上述第二份读数仍给精确阶 $g$，因为 (3) 直接给反向。

## 五　三面检验的精度结论

每个 $s\ge1$，要求 $\ell^j j^*\nu$ 模 $\ell^{j+s}$ 是实际代数类。若 $I=0$，没有有限 $j$。否则最小 $j$ 恰为 $v_\ell(g I_D)$，**不随 $s$ 变化**。在只模掉原整上同调的挠之后，最小 $j$ 恰为 $v_\ell(d I)$。两种精度的差只可能在二出现，而且恰在 $I$ 为奇数时差一级。

[纯二阶表](./03-odd-surfaces.md)在 $X$ 上模二等于 $\nu$。不论行列式是否代数，它在 $U$ 上的模二读数均不能由普通代数循环模二得到，因为 $g$ 偶。若允许将该读数与同一模二代表的整上同调挠修正，则恰当 $dI$ 为奇数时可以。对于 $\rho$ 而言，只允许 $2^a$ 次单位根外积加任意读数核调整，条件为
$$
                  2^{a-1}j^*\nu\in 2^a Q'
                  \quad\text{在 }Q'\text{ 中}.
$$
这是由自由格到 $\mathbb Q_2/\mathbb Z_2$ 系数张量的单射直接得到。最低 $a$ 为 $1+v_2(dI)$，若 $I=0$ 则不存在。这里 $I$ 的值尚未确定，不能把 (1) 当作已求出了行列式的有理代数性。
