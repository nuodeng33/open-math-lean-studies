# 二十一个输入的整左逆与删除两道方程的失败

**手证。** 取[第 04 份](./04-two-quotients.md)的皮卡数一 K3，超越自同态域为 $\mathbb Q$。该页只检验规定的一枚模二输入。以下同时计算所有阶和所有曲面输入。改变开补有一个精确代价。把单个光滑除子换成由两道以上丰沛方程横截得到的完整交后，原来可能落入代数常数表的非零测试全部失效，**即使行列式已经代数也一样**。

## 一　记号和主张

沿用 $X=S^{21}$，$A=H^2(S,\mathbb Z)=\langle e,f\rangle\perp W$，$h=e+d f,\ z=e-d f,\ g=2d$。$G=\Delta-p1-1p$。定义整线性映射
$$
 \Phi(a)=\sum_{i,M} a_i\prod_{jk\in M}G_{jk},\qquad
       a=\alpha h+\beta f+v,\quad v\in W,\qquad
 L=A/\mathbb Z h=\mathbb Z f\oplus W .
$$
这里 $M$ 是其余二十处的全部完美匹配。$\Phi(h)$ 代数。设 $Y_s$ 为 $s$ 道丰沛方程的光滑横截完整交，要求中间交也光滑，$1\le s\le21$。$s=1$ 时取总极化 $H=\sum h_i$。写 $j_s:U_s=X\setminus Y_s\hookrightarrow X$，以及
$$
 Q_s=H^{42}(U_s,\mathbb Z)/\operatorname{cl}\mathrm{CH}^{21}(U_s),\qquad
 Q'_s=Q_s/\operatorname{im}H^{42}(U_s,\mathbb Z)_{\rm tors} .
$$
映射 $\bar\Phi_s:L\to Q'_s$ 由 $j_s^*\Phi$ 给出。

**结论。** 存在整群同态 $P_s:Q'_s\to L$ 使
$$
            P_s\bar\Phi_s=
           \begin{cases}
             2\,\mathrm{id}_L,&s=1,\\
             \mathrm{id}_L,&s\ge2 .
           \end{cases}                                           \tag{1}
$$
实际的读数甚至消去所有从 $X$ 限制下来的整霍奇类。$s=1$ 的二对 $W$ 上不可删。

令 $\rho_s$ 为[第 11 份](./11-deletion.md)的可除系数读数，$D_{\mu,s}$ 为实际余维二十一循环乘 $\ell$ 幂阶单位根的子群。$U_s$ 的相关权至多四十三，因 $Y_s$ 光滑射影，Gysin 的右端来自 $H^{43-2s}(Y_s)(-s)$。对 $\ell$ 幂阶分母 $N$，以曲面有限提升和 $G$ 的外积作出真正的
$$
  \beta_N(j_s^*\widetilde\Phi(a))\in\mathrm{CH}^{22}(U_s,1)\{\ell\},
       \qquad \rho_s\text{ 的值为 }j_s^*\Phi(a)/N .
$$
因此有同态
$$
 L\otimes\mathbb Q_\ell/\mathbb Z_\ell\longrightarrow
  \mathrm{CH}^{22}(U_s,1)\{\ell\}/(D_{\mu,s}+\ker\rho_s).
$$
可直接在读数端定义它，无须另行选择相容提升。其核恰为
$$
 \boxed{
 \begin{array}{c|c}
   s\ge2\ \text{或}\ \ell\ne2 &0\\
   s=1,\ \ell=2,\ D\ \text{非有理代数} & \tfrac12 W/W\\
   s=1,\ \ell=2,\ D\ \text{有理代数} & \tfrac12 L/L .
 \end{array}}                                                     \tag{2}
$$
这里 $D=\operatorname{Alt}(z,W)$ 为待定的原始行列式。本篇不判定 (2) 最后两行何者发生。

## 二　恰为一的配对及两种整读数

取 $W=U_{\rm hyp}^2\perp E_8(-1)^2$ 中一组双曲基 $u,w$。其余部分可放九对向量，组内交数为一，组间正交。每份 $E_8(-1)$ 可用以下四对，取通常 $E_8$ 的负欧氏内积，坐标单位向量记 $\varepsilon_i$。
$$
 \begin{gathered}
  (\varepsilon_1-\varepsilon_2,\varepsilon_2-\varepsilon_3),\qquad
  (\varepsilon_4-\varepsilon_5,\varepsilon_5-\varepsilon_6),\\
  (\varepsilon_7-\varepsilon_8,(+++----+)/2),\qquad
  (\varepsilon_7+\varepsilon_8,(++++++--)/2).
 \end{gathered}
$$
加减号各表一枚 $\pm1$。这里只要求组内交数一，未把这些根误作整基。记十八枚向量按组排列为 $R$。对二十一个二次类的有序输入，以各槽交积取整读数。直接配对只有一份匹配能留下，所以
$$
 \begin{array}{c|c}
      \text{有序输入}&\Phi(c)\text{ 的读数}\\ \hline
      (f,u,w,R)&(c,f)\\
      (w,z,f,R)&(c,w)\\
      (z,u,w,R)&(c,z)\\
      (u,u,w,R)&2(c,u).
 \end{array}                                                     \tag{3}
$$
最后一行有两份同号贡献，因两处 $u$ 可任选。第二行用 $(z,f)=1$。

$W$ 的整格由上述类型的 $u$ 生成。确实，连同 $u,w$，对任一正交补向量 $x$ 使用
$$
 u'=u+x-\tfrac12(x,x)w,\qquad w'=w .
$$
把补向量 $y$ 送到 $y-(x,y)w$。这是整等距变换，将其余九对也一起送过去。由 $x=u'-u+\tfrac12(x,x)w$ 得到生成性。因 $W$ 幺模，只要能读全部 $(v,u)$ 就能整恢复 $v$。

对任一这样的双曲对，用[第 04 份](./04-two-quotients.md)的等距变换
$$
   \sigma_u(w)=w+z+d u,\quad
   \sigma_u(f)=f-u,\quad \sigma_u(e)=e+d u.
$$
它固定 $u,h$ 和其余补方向，在各槽同时作用。因 $G$ 不变，
$$
   (\sigma_u-1)\Phi(a)=\Phi(c),\qquad
                 c=(v,u)z+(d(v,u)-\beta)u .                     \tag{4}
$$
$\sigma_u$ 属于本原上的特殊正交群，故 $\sigma_u-1$ 消去 $X$ 上全部有理霍奇类。这是上同调上的作用。

## 三　为何从两道方程开始严格失败

$H^{42}(X)$ 到 $H^{42}(U_s)$ 的核由乘 $[Y_s]$ 给出。因 $42-2s<42-s$，整弱 Lefschetz 识别 Gysin 源，且尾项 $H^{43-2s}(Y_s)$ 无挠，故像为整直和因子，允许把定义在其上的整同态延拓到全开集。每个开集循环可以取闭包。

每个除子在 $X$ 上都是 $h_i$ 的线性组合。投到全二次项后，$[Y_s]$ 乘任意类的每一项至少有 $s$ 处为 $h$，因为同一位置两次乘 $h$ 已越过二次。$s\ge2$ 时，(3) 的前两行都至多有一处输入不与 $h$ 正交，故都消去 Gysin 像。$\sigma_u-1$ 保持这个像。将这两行用在 (4) 上，就读到 $(v,u)$ 和 $d(v,u)-\beta$。由第二节可整恢复 $(\beta,v)$，证明 (1) 的第二行。

此时非零的 $L\otimes\mathbb Q_\ell/\mathbb Z_\ell$ 输入，连在整周期读数上都不可能由代数常数表实现，允许任意阶单位根与任意核调整也无济于事。这里的完整交指删去**共同零点集**，并非依次删去每个除子。

## 四　只删一张总极化时

(3) 第四行的全部输入都在 $h^\perp$，且有重复，故不但消去 $H$ 的像，也消去所有完整射影霍奇类。后者投到 $V^{\otimes21}$ 只可能为交替行列式。因此对 $\Phi(a)$ 可整恢复 $2v$。将第三行用在 (4) 上，读到 $-g(v,u)$。将第四行交换 $u,w$ 后用在 (4) 上，得到 $g(v,u)-2\beta$。相加取负号恢复 $2\beta$，这就证明了 (1) 第一行。

(1) 使得可除系数下的核最多来自二挠。为核对 $W/2$ 全部进入核，把 $v\in W$ 和纯二次逆交型模二展开。$G$ 在 $\langle h,f\rangle$ 上的部分是 $h\otimes f+f\otimes h-gf\otimes f$。模二时 $W$ 的逆交型可用十对辛基。若固定的 $v$ 是一枚辛基向量，匹配中再使用其所在的一对会因两份单点选择消去，任意其它基对重复出现会因阶乘消去。故 $\Phi(v)\bmod2$ 的每一项恰有十九处 $W$，再有 $h,f$ 各一处，交换这两处时系数相同。线性性给一般 $v$。

于是存在整张量 $T_v$，每一项是十九份 $W$ 及两槽的 $f\otimes h-h\otimes f$，使得
$$
           \Phi(v)\equiv T_v\pmod2,\qquad
                    g j_1^*T_v=0 .                              \tag{5}
$$
第二式是 $H$ 乘上同一批十九份 $W$ 和两槽的 $1\otimes z-z\otimes1$，直接使用 $hz=0,\ z=h-gf$，按符号调整。由 (5) 得 $\bar\Phi_1(v)$ 在 $Q'_1$ 中总可除二，因此二在 (1) 中不可去。$f$ 方向 $\Phi(f)\equiv\nu\bmod2$，恰由[第 03 份](./03-odd-surfaces.md)的行列式检验决定是否进入核，证明 (2)。

## 五　保留原整挠时，对每个模数的判定

沿用[第 04 份](./04-two-quotients.md)的指数 $I_D$，允许 $I_D=0$。对任意 $N\ge1$，$j_1^*\Phi(a)$ 模 $N$ 是实际普通代数循环类的充要条件为
$$
 \boxed{\quad
      (\beta,v)\in N L \quad(N\text{ 奇}),
 \qquad
 \begin{cases}
    (\beta,v)\in t L,\\
    \gcd(N,g)\mid v,\\
    \gcd(N,g I_D)\mid\beta
 \end{cases}
      \quad(N=2t).
      \quad}                                                     \tag{6}
$$
向量整除按自由格理解。若先模去原上同调挠得到 $Q'_1$，偶数情形删去第二个条件，第三个条件改用 $d I$。

证明。(1) 给出 $N\mid2(\beta,v)$，处理奇数情形并给出偶数第一项。接着在十九处用 $u,R$ 作收缩，其余两处只留 $\langle 1,h,f,p\rangle$。此投影消去完整射影霍奇类在下述读数上的贡献。具体说，若两处都为二次，则十九份 $W$ 无法自行两两配对，$W$ 对 $\langle h,f\rangle$ 正交，行列式也不能容许两枚共线的本原输入。若两处为 $1,p$，仅剩十九个本原输入，没有非零的特殊正交不变量。于是可用[第 04 份的 $\psi$](./04-two-quotients.md)，它在 $H$ 的像上全为 $g$ 倍。在 $\Phi(a)$ 上，投影只留下
$$
             (v,u)(h\otimes f+f\otimes h-gf\otimes f),
$$
所以 $\psi$ 给 $(v,u)\bmod g$。取所有 $u$ 得第二个必要条件。

这两个条件已足够让 $v$ 分量消失。写 $v=t v'$。若 $2$ 整除 $v'$，结论立即成立。否则 $v_2(t)\ge v_2(g)$，这里 $v_2$ 指二进估值，因而 $\gcd(N,g)\mid t$。由 (5)，$t j_1^*\Phi(v')$ 模 $N$ 是 $t j_1^* T_{v'}$。后一项被 $g$ 杀且 $\gcd(N,g)\mid t$，故为 $N$ 倍。剩下的 $\beta$ 分量在模 $N$ 等于 $\beta j_1^*\nu$，第 04 份的精确阶给第三项的充要性。$Q'_1$ 的断言同理，此时 (5) 中的挠本来就消失。

本页 (2) 精确区分单除子和多道完整交，可用于检验改开补的提案。它没有把单除子情形最后一枚 $f/2$ 送入核，也没有证明它在核之外。
