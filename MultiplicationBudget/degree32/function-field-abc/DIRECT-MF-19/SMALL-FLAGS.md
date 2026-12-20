# 常数投影在小 K 端的有界四次旗分类

固定 [SMALL-CONSTANT](SMALL-CONSTANT.md) 的一般 26 个实标签，
只让 \(s=S_0\) 变化。用 [CONSTANT-FIBRE §1](CONSTANT-FIBRE.md)
的 \(x,y,z,j,\tau,p,\beta,T,\Lambda,k,u,w,L,g\) 及七行方程。
令
\[
 m=3xy-4z=-4j,\quad d=p\beta,\quad T=(3d-m)/4,\quad
 \rho=B_{15}=\tau/K,\quad R=|\rho|,\quad c_i=R_i/\tau .
\]
故 \(B_i=\rho c_i\)。记 \(E=S^\circ_3-S_3,\ A=D_2,\ D=D_1,\ P=P_7\)，
\(G,J,J'\) 保留原名。取任一有限 \(s_*\)，置
\[
 Z=k(s-s_*),\qquad
 \nu=-\operatorname{sgn}\left(
 u\det\frac{\partial(E,A,D,P,G,J)}{\partial(a,b,L,u,w,g)}\right).
\]
这里固定 K 求导，按 \(q=\sqrt K>0\) 计一次。用 \(F_6=\lambda u,\ F_5=\lambda w,\
F_3=\lambda(h+B_{15})\) 三行代替 G、J 时，等价定向是源
\((a,b,L,K,u,w,\lambda,g)\)，靶为前四行、这三行的左减右、K。
消 \(\lambda\) 主元 \(-u\)，余两行是 \(-G/u,J/u\)，再计行列换序即得上式。

**定理。** 在 \(K\downarrow0\) 的任意实逆列上，若 a、b 有界，则最终落在
[原十三支](SMALL-CONSTANT.md)和下表各实支的并中。所列的三个六次式
各有六个互异非零复根，每个实根给一条实支。表中方向或大小如未注明均指首项。
所有实支都给原图正则真逆。沿用原页的一般性约定，
以下新增的非零条件也只须删去真代数子集。

| 附加族 | 尺度 | \(\nu\) | \(\operatorname{sgn}Z\) |
|---|---|---|---|
| §3 的 \(C(p)=0\) | \(g/L^2\to3/2,\ L\asymp\rho\)（按绝对值） | \(\operatorname{sgn} C'(p)\) | \(\operatorname{sgn}Y_c(p)\) |
| §4 的 \(B(p)=0\) | \(L\sim\rho^2/(9m A_9),\ g/L^2\to1\) | \(-\operatorname{sgn}(A_9\tau B'(p))\) | \(-\operatorname{sgn}A_9\) |
| §5 的 \(N(b)=0\) | L 有界，\(u\sim\rho/(y-3b)\) | \(\operatorname{sgn}N'(b)\) | \(\operatorname{sgn}(\tau Z_b(b)/(y-3b))\) |
| §7 退化轴 | \(|L|\asymp\sqrt R,\ |u|\asymp R^{3/2}\) | \(-\operatorname{sgn}(L\tau)\) | \(\operatorname{sgn}(y\tau H_0)\) |

末行有两实支或没有实支。特别，新增各组的 \(\sum\nu\) **分别为零**。
另记 \(I(f,W)=\sum_{f(r)=0,\ r\in\mathbb R}\operatorname{sgn}(f'(r)W(r))\)。
附加各组的 \(\sum\nu\operatorname{sgn} Z\) 依次为
\[
       I(C,Y_c),\qquad 0,\qquad I(N,\tau Z_b/(y-3b)),\qquad 0.      \tag{1}
\]
这是两个单变量实指数，根多项式都不读 \(c_{11}\)，判号函数对 \(c_{11}\)
的斜率分别是 \(m/3,\tau\)。故固定其余一般标签后，\(|c_{11}|\) 足够大时
四个和也各自为零。这里只计有界旗的**附加**分支，未控制无界旗、有限 K 的
极点或实曲线的连通性，没有由此判定 \(d(6)\)。

## 1　通用估计

以下允许抽子列，\(\ll,\gg\) 表示严格小阶及其反向关系，
\(\lesssim,\gtrsim\) 允许同阶。记 \(\ell=1+|L|\)，\(N_0=\max(\ell,R)\)，
\(n=\max(|u|,|w|)\)。直接用除法有
\[
\begin{aligned}
 2uw &=TL^2-\rho L+O(N_0),\qquad
 \Lambda=-TL+\rho/2+O(1),\\
 A&=2ug+(a-x)u^2+w^2+pL^3+O(N_0\ell+K n),\\
 D&=2wg+(3b-y)u^2+2\Lambda u-2(x-3a)uw+\beta L^3+O(N_0\ell+Kn),\\
 P&=2gk+3L^2(\beta u+pw)+8Luw+\rho L^2+O((n+N_0)^2).
\end{aligned}                                                       \tag{2}
\]
在 P 的误差中不含纯 \(R^2\)，更精确可用
\(O(n^2+N_0(n+\ell))\)，因为 P 对各 \(B_i\) 联合仿射。
由 CONSTANT-FIBRE §1 的投影论证，可在一般 26 项的充分小 K 上
先用 \(uwk\ne0\) 的原图。以下实际构造的各支也会检查两门守卫
\[
     D_L=4Tuw+2\Lambda k,\qquad D_p=4Tuw+2k(k+2\Lambda).
\]

## 2　\(|L|\gtrsim R,\ n=O(|L|)\)

先有 \(g=O(L^2)\)。否则用 \(\epsilon=L^2/g\to0,\ H=\rho/L\)，
由 A、D 有 \((u,w)/L=-\epsilon(p,\beta)/2+o(|\epsilon|)\)，
由 E 有 \(T=H+O(\epsilon^2+1/|L|)\)。
P 给 \(2k/L=O(|\epsilon|)\)，故 \(H\to0,\ d\to m/3\ne0\)。
再看 P 有 \(k/L=o(|\epsilon|)\)，因为 g 以外各项除以 \(L^3\) 都趋零。
代入 \(k=\Lambda-\beta u-pw\)，得
\(H\sim2d\epsilon\)，这里 \(1/|L|=o(|H|)\)。
J 的 \(g^2\) 系数为 \(p\Lambda-a(\beta u-pw)-Tu\)，
g 系数除以 \(L^3\) 后极限为零（在 \(H=u/L=w/L=0\) 首项为 \(3pT\)），
常数项为 \(O(|L|^5)\)。故 \(J/(g^2 L)\sim-pH/2\ne0\)，矛盾。

置 \(t=1/L,\ U'=u/L,\ V'=w/L,\ \gamma=g/L^2\)。
若 \(\gamma\to0\)，则 \(p,\beta\to0\)，由 E、P 得
\(2U'V'\to j-\lim H,\ 4j-3H\to0\)，故两者都不趋零。
但 \(J/L^5\) 的极限为 \(-2j\lim U'\)，矛盾。
若 \(d\to0\) 而 \(\gamma\) 极限非零，则
\(2\gamma(U',V')+(p,\beta)\to0\)。
E、P 迫 \(H\to j,\ \gamma\to1\)。

**为什么 d 趋零也能排掉。** 对固定 \(p,\beta\)，取 \((U',V',\gamma,H)\)
作未知量，直接用 \(t=KH/\tau\)。在
\[
    (-p/2,-\beta/2,1,(d-m)/4)
\]
四高首式的行列式是 \(d-m\)。所以在 \(d=0\) 附近解这四式也解析。
用 SMALL-CONSTANT (4) 的 \(\mathcal G,\mathcal J\)，其首项是按
\(t=KH/\tau\) 消元后 \(2G/L^5,J/L^5\) 各除 \(t^2\)，再分别乘 H、\(H^2\)
得到的极限。它们在 \(d=0\) 也成立，因为已在 \(d\ne0\) 成立且解析。
同样用 \(wJ-uJ'=-(h+B_{15})G\)，第三个首项为
\[
       \frac{\beta\mathcal J-H\widehat h\mathcal G}{p},\qquad
       \widehat h=-T+H/2-(bp+a\beta)/2,
\]
此处分式可约 p，H 取中心值。若 \(p=0\ne\beta\)，
\(\mathcal G=0\) 先定有限个 \(\beta\)，第三式对 \(S_3\) 的斜率为
\(\beta m^2/32\ne0\)。若 \(\beta=0\ne p\)，用 \(\mathcal G\) 先定 p，
再用 \(\mathcal J\) 对 \(S_3\) 的非零斜率 \(pm^2/32\)。
二者同零时 \(\mathcal J\) 本身一般非零，由该页 (5) 立见。

**非零 d。** 现用 SMALL-CONSTANT 的
\(U=U'/p,\ V=V'/\beta,\ h=H/d,\ r=T/d\)，
按该页将高行乘 t 的相应幂，记为 \(E_t,A_t,B_t,P_t\)，
并用该页的 \(G_*,H_*,Y_*\)。
先把 \(p,\beta,h\) 作为系数，用前三行解 \(V,\gamma,r\)，
再按 \(d=m/(3-4r)\) 恢复固定 \(z\)；在零阶这一步的解只依赖 U、h。
当 \(t=0\)，有 \(V=U,\ \gamma=-1/(2U),\ r=h+2U^2\)。
代入后
\[
 \begin{aligned}
 P_t|_0 &=d(2U+1)(h+8U^2+4U)/(2U),\\
 H_*|_0 &=-pd(2U+1)^2(4hU+h+8U^3+4U^2)/(8U^2),\\
 Y_*|_0 &=d(2U+1)(2hU-h+40U^3+20U^2)/(8U^2).
 \end{aligned}                                                        \tag{3}
\]
所以只有 \(U=-1/2\) 或 \((U,h)=(-1/3,4/9)\)。
前者若 h 极限非零，正是原十三支，按 SMALL-CONSTANT §3 的简单性穷尽。
若 h 趋零，须保留 §4 的额外尺度。

## 3　\(\gamma=3/2\) 的六次式

在
\[
     (U,V,\gamma,h,r)=(-1/3,-1/3,3/2,4/9,2/3)
\]
有 \(d=3m\)。记 \(R_5=(E_t,A_t,B_t,P_t,H_*)\)，
以方括号表示这个中心的取值，\(f_i=[t^i]f\)。
在 \(p,\beta\) 保持独立下，记前述五变量微分为 \(\partial\)。
定义
\[
 \begin{aligned}
 C(p)&=1152p^3[(G_*)_1],\qquad
 V_0=-[\partial(R_5)_0]^{-1}[(R_5)_1],\\
 Y_c(p)&=[(Y_*)_1]+[\partial(Y_*)_0]V_0 .
 \end{aligned}                                                       \tag{4}
\]
最后代 \(\beta=3m/p\)。五阶行列式 \(p^5\beta^4/6\)，
C 的首项 \(25y p^6\)，常数 \(2700m^3\)，对 \(S_{10}\) 的斜率 \(2592m p^2\)。
故一般有六个简单非零复根。这里及下文的同类判断，是将带独立标签的方程
解成非常数有理函数的纤维，避开有限个临界值与固定根即可。
\(G_*/t\) 的最后一行由这些根横截。
\(tk\to 2m/3,\ t^2D_L\to 8m^2/9\)。
\(Y_*,t^2D_p\) 零阶均为零，一阶值按 (4) 最后一式算，
对 \(c_{11}\) 的斜率分别为 \(d/9,-1152d^2/5832\)，
而 C 不读 \(c_{11}\)，故二者均一般非零。
以上零阶消项对每个 \(p,\beta\) 恒成立，无需在这些一阶值中另加恢复
\(\beta\) 的导数。\(Z/L^4\to Y_c(p)\)，固定的 \(s_*\) 不影响首项。

**两平衡族的公共取向。** 换到列 \((U,V,\gamma,h,r,p)\)，
行 \((E_t,A_t,B_t,P_t,H_*,G_*)\) 后，\(\nu\) 为新行列式号乘
\(\operatorname{sgn}(m\tau)\)。确实先用列
\((p,\beta,L,U,V,\gamma)\)，换元行列式 \(dL^4/16\)。
再将 \(\beta,L\) 改取 \(r,h\)，主元为 \(4d^2/(mp),-L/h\)，
余下列置换为偶。六行清 t 的指数和为 23，G 行的附加主元
\(2(g+K/4)>0\)，最后两行换序。合并 \(-\operatorname{sgn}u\)
及 \(U<0\) 得所述号。这里 \(t=Khd/\tau\)，各行的隐式 t 依赖均须保留。
本节 \(G_*\) 再除 t，合并五阶行列式号及
\(C'/(1152p^3)\)，即得表中第一行。

## 4　\(|L|/R\to\infty\) 的六次式

取 \(U=-1/2+\xi\)，因 \(h=\rho t/d\)，有 \(t=o(h)\)，\(d\to m\)。
用 (3) 及 [RESONANT-FIBRE §2](RESONANT-FIBRE.md) 的中心一阶导数，
在前三行消元后有
\[
\begin{aligned}
 P_t&=d(8\xi^2-2h\xi)+(A_9+o(1))t+O(\xi^2(|\xi|+|h|)),\\
 G_*/t&=(B_*+o(1))\xi+O(t),\\
 H_*&=pd(2h\xi^2-4\xi^3)+O(\xi^3(|h|+|\xi|))\\
 &\qquad +(-2pA_9-(x+p)B_*/8+o(1))\xi t+O(t^2).
\end{aligned}                                                        \tag{5}
\]
其中 \(B_*\) 是在 \(h=\xi=0,\ \beta=m/p\) 处对
\((G_*)_1\) 作 \((1,1,2,0,-2)\) 方向导数，列次序同 §3。
脚本核验 \(B(p)=16p^3 B_*\) 是六次式，首项 \(yp^6\)，常数 \(4m^3\)，
对 \(S_{10}\) 的斜率 \(32mp^2\)，故一般也有六个简单非零复根。
(5) 的余项在 h 趋零时一致：把 K 先独立看成有界数，
\(B_i=Lhd c_i\)，含 K 的项在上述各清幂行至少有 \(t^2\)，
所以没有来自 \(K=t\tau/(hd)\) 的隐藏极点。
\(G_*,H_*\) 的一次 t 系数在 \(\xi=0\) 对每个 h 都为零，
这里包括解前三行后的修正，见 SMALL-CONSTANT §1。
中心值 \(A_9\) 同该页。

由首式 \(t=O(|\xi|(|\xi|+|h|))\)，所以 \(\xi\ne0,\ t=o(\xi)\)，
第二式给 \(B_*\to0\)。用第三式除以 \(p\xi\) 后与两倍首式相加，
得 \(12\xi^2-2h\xi=o(|\xi|(|\xi|+|h|))\)。
于是 \(h\sim6\xi,\ t\sim4m\xi^2/A_9\)，即
\[
           \xi/K\to X=3A_9/(2\tau),\quad h/K\to W=6X .
\]
反过来用 \(\xi=KX,\ h=KW,\ t=K^2dW/\tau\)。
依次将 \(P_t,H_*,G_*\) 除以 \(K^2,K^3,K^3\)，解析延拓到零。
写 \(\lambda=mW/\tau\)，末式为 \(\lambda B_* X\)。
在它的零点上前两式为
\[
     m(8X^2-2WX)+\lambda A_9,\qquad
     pm(2WX^2-4X^3)-2p\lambda A_9 X .
\]
对 \((X,W)\) 的行列式是 \(8X^3m^2p\)，故每根给唯一近支。
前三行对 \((V,\gamma,r)\) 的行列式是 \(-2m^2\)，
列从 §3 次序改成 \((V,\gamma,r,U,h,p)\) 是偶置换。
合并 \(\lambda X B'(p)/(16p^3)\) 即得表中第二行取向。

\(tk\to m/2\)。在 (3) 的代换上
\(t^2D_L\sim4m^2\xi,\ t^2D_p\sim14m^2\xi^2\)，
\(Y_*\sim-2m\xi^2\)，后两者在中心由前三行解出的 t 一阶修正均为零。
故 \(Z/L^4\to -A_9/2\)。

## 5　\(|L|=o(R),\ n=O(R)\)

**先排除 \(n=o(R)\)。** 此时 \(k\sim\rho/2\)，P 迫
\(g=O(\ell^2+n)\)。若 L 有界，A 给 \(w^2=O(u^2+R)\)，D 再给
\(R|u|=O(u^2+R)\)，故 \(u=O(1),\ w,g=O(\sqrt R)\)。
J 中 \(-\rho^3/8\) 独大。若 L 发散，则
\(2uw\sim-\rho L\)，两者都严格大于 \(|L|\) 的量级。
当 \(n\gtrsim L^2\) 时 A 迫 \(w=O(u)\)，D 中 \(\rho u\) 独大。
余下 \(n=o(L^2)\)，P 给 \(g\sim3L^2\)。
A、D 分别给 \(w^2\sim-6uL^2,\ 6wL^2\sim-\rho u\)。
故 \(u^2\sim3L^3\)，五个量 \(L,u,w,g,\rho\) 按权 \(4,6,7,8,9\)
同时非零。用此权缩放，G 的 25 权项在首式上为 \(-24 L^3uw\ne0\)。

**再取 \(n\asymp R\)。** 小项为 \(O(\ell)\)，大项的 D 行给
\(g=O(R+\ell^3/R)\)。若 \(|L|\gg R^{2/3}\)，P 迫
\(\beta u+pw\sim\rho\)，而小项的 D 行迫相应的 \(\beta\) 或 p 趋零，矛盾。
故 \(|L|=O(R^{2/3}),\ g=O(R)\)。若大项是 w，
A 迫 \(|L|\asymp R^{2/3}\)，G 的首项 \(4Lw^3\) 非零。
故大项是 u。若 L 发散，则
\[
       G= -u^2 L\left(4(3b-y)u+3\rho+o(R)\right)
\]
这里表示除以 \(-u^2 L\) 后的加法展开，已用 \(2uw\sim-\rho L\)。
可按 \(L,u,w,g,R\) 的 \((0,1,0,1,1),(2,3,2,3,3)\) 两端权界核对。
于是 \(4(3b-y)u\sim-3\rho\)，D 迫 \(\beta L^3\sim-\rho u/4\)，
再由 P 得 \(\beta u\sim\rho\)。这会给 \(4(3b-y)+3\beta\to0\)，违反 \(y\ne0\)。

**余下 L 有界。** 用 \(\eta=\rho/u,\ \gamma=g/u\) 及
\(J_s=J-2u^2D\)。以
\[
         (D/u^2,\ A/u^2,\ P/u^2,\ E/u,\ G/u^3,\ J_s/u^3)             \tag{6}
\]
取 \(K=0\) 的值，即 \(B_i/u=\eta c_i,\ 1/u=K\eta/\tau\)。
这是各首式的精确定义。前两行定 \(\eta=y-3b,\ \gamma=(x-a)/2\)。
第三行为
\[
     -(15ab-3ay-9bx+2z+xy-2\eta c_{13})/2.
\]
故 \(y-5b\ne0\)（为零时一般不相容）。继续解 \(a,w,L\)，
主元为 \(3(y-5b)/2,2,\eta\)。在这五次代入后，令
\[
       N(b)=216(y-5b)^3[J_s/u^3],\qquad Z_b(b)=[Z/u^3].
\]
N 为六次式，首项 \(-16875b^6\)，
\(N(y/5)=8y(2c_{13}y+2xy-5z)^3/125\)，
对 \(S_7\) 的斜率为 \(-216(y-5b)^3\)。
故一般根均简单且避开 \(0,y/3,y/5,y\)。
N 不读 \(c_{11}\)，\(w,Z_b\) 对它的斜率分别为 \(-\eta/2,\eta\)。
所以一般根上的 \(w,Z_b\) 均非零。
由 \(k/u\to(5b-y)/2,\ (k+2\Lambda)/u\to(y-b)/2,\ \Lambda/u\to\eta/2\)，
两守卫也都非零。每根由隐函数给唯一近支。

为计号，列先由原序换为 \((a,b,L,\eta,w,\gamma)\)，
换元行列式 \(-u^2/\eta\)，行除 u 的总指数为 13。
(6) 的行置换为偶，列再换为 \((\eta,\gamma,a,w,L,b)\) 也是偶。
首两主元为 1、2，合并后三个主元及 \(N'/(216(y-5b)^3)\)
得 \(\nu=\operatorname{sgn} N'\)。Z 的符号由 \(u^3 Z_b\) 给出。

## 6　\(n\gg N_0\) 的普通轴

设大项为 \(z_1=u\) 或 w，另一项为 \(O(N_0\ell/n)\)。
大项对应的 A 或 D 行给 \(g=O(n+\ell^3/n)\)。
本节先取 w 大，或 u 大而 \(3b-y\) 离开零。
小项行的大项平方系数分别为 1、\(3b-y\)，由 (2)
即得 \(n^2=O(\ell^3)\)，特别 \(|L|\to\infty,\ g=o(L^2)\)。
依 u、w 为大项的顺序分别记
\[
        (\eta,\alpha,\epsilon)=(\beta,-y/4,1),\quad(p,1,-1).
\]
由 P 得 \(\eta z_1=O(N_0)\)，故 \(\eta\to0\)，
小项行的大项平方系数趋于 \(\alpha\ne0\)。
再用该行，\(n^2=O(N_0\ell^3/n)\)，其中 \(N_0 n\) 可先吸收。

于是 \(1\le r_0=N_0/\ell\ll C=n/\ell,\ C^3=O(r_0\ell)\)。
大项为 \(O(\ell C)\)，小项为 \(O(\ell r_0/C)\)，
\(g=O(\ell^2/C),\ \eta=O(r_0/C)\)。由两条低行
\[
 \begin{aligned}
 G&=-4\epsilon\alpha L z_1^3+o(r_0\ell^5),\\
 J_{\rm big}
 &= z_1(3L^3\eta z_1-2L^3\rho-4L^2uw+2\alpha z_1^3)+o(Cr_0\ell^5),
 \end{aligned}                                                       \tag{7}
\]
其中 \(J_{\rm big}=J\) 或 \(J'\)。具体核法为在除过所示尺度后，
单项 \(\ell^i r_0^j C^h\) 满足
\(i\le0,\ 3i+h\le0,\ 2i+j+h\le0\)，
代 \(\ell\gtrsim C^3/r_0,\ C/r_0\to\infty\) 即知只有
\(3i+h=0\) 可能保留，合并正是 (7)。

第一行使 \(n^3=o(N_0\ell^3)\)。小项行再给
\(\eta z_1=o(N_0)\)，因为大项平方已是 \(o(N_0\ell^3/n)\)，
其余误差也是小阶。故 P 除以 \(L^2 N_0\) 后得
\((4jL-3\rho)/N_0\to0\)，迫使 \(|L|\asymp R\)。
但 (7) 第二行除以 \(z_1 L^4\) 后趋于 \(-2j\ne0\)。
本节情形全部排除。

## 7　\(n=|u|\gg N_0,\ 3b\to y\)

此处 \(\beta\to-y/3\ne0\)。若 \(L^2/n\to\infty\)，则
\(g=o(L^2)\)，P 中 \(3\beta u L^2\) 独大。因此 \(L^2=O(n)\)，
\(w=o(\sqrt n)\)。取 \(v=z/y\)，由 A、P 得
\[
      g/u=(x-a)/2+o(1),\qquad a=x-v-L^2/u+o(1).
\]
使用
\[
     G_2=G+4LuD,\qquad
     J_2=J-2u^2 D-2LuP-4Lu(x-3a)D-4Lu\beta A .
\]
在 \(L,u,w,g,R\) 的权 \((1,2,1,2,2)\) 下，
\(J_2\) 的七权项在 \(w/\sqrt n,\ R/n\to0\) 及上两次代入后，
只剩 \(5y L^3u^2/3\)。故 \(L=o(\sqrt n)\)，特别 \(a\to x-v\)。

令
\[
 I=\frac y{24}(16x^2-24xv+6v^2-16S_{12}+24S_9/y),\qquad
 H_0=-I,\qquad
 C_0=2S_{10}y/3+4 S_{12}y(v-x)/3-S_7+S_9(x-v)
       +2x^3y/3-4x^2z/3+3xyv^2/4-5y^3/27-yv^3/12 .
\]
一般 \(I\ne0\)。由 E，\(w=-\rho L/(2u)+o(1)\)。
有
\[
        G_2/u^3=I+\rho L/u+o(1+R|L|/n).                            \tag{8}
\]
这里用三组权，仍按上文五量的次序。
在 \((0,1,0,1,1),(1,2,0,2,1),(1,2,1,2,2)\) 下，
\(G_2\) 的界分别为 3、6、7。
当 \(R\ell/n=O(1)\) 时，以 \(w=O(1),R=O(n/\ell)\) 代入，
在 \(1\le\ell=o(\sqrt n)\) 两端用前两组界。
当 \(R\ell/n\gtrsim1\) 时，以 \(w=O(R\ell/n)\) 代入，
按 \(1\lesssim R\ell/n\ll\ell\ll\sqrt n\) 用全部三个界。
两者都只有 \((1,3,0,3,2)\) 的九权项可保留：
第一种在 \(\ell\) 有界时，含 R 的顶次项因 \(R=o(n)\) 消失，
\(\ell\) 无界时两端都须达界；第二种将总尺度先除以 \(n^2R\ell\)，
在 \(R\ell/n,\ n/R,\ \sqrt n/\ell\) 三个因子中，指数分别为
第三组权减 7、第二组权减 6、第一组权减 3 的两倍。
后两个因子趋于无穷，其指数必须均为零。首项代入即为 (8)。

所以 \(\rho L/u\to H_0\)，且 \(|L|\to\infty,\ w\to-H_0/2\)。
现在 \(R\asymp n/|L|\)，
\(J_2\) 在第一、二组权下分别至多 3、7，
在 \((1,3,0,3,2)\) 下至多 9。
代入 R 的量级后，\(J_2/u^3\) 中的单项按 \(n^i |L|^j\) 计，
有 \(i\le0,\ 3i+j\le0,\ 2i+j\le1\)。
所以除以 \(1+|L|^3/n\) 后也只须算 \(3i+j=0\)，得
\[
     J_2/u^3= C_0+(x-v/2-c_{13})\rho L/u+5yL^3/(3u)
                         +o(1+|L|^3/n).
\]
于是 \(L^3/u\to W_0=-3(C_0+(x-v/2-c_{13})H_0)/(5y)\)，
由 \(S_7\) 主元，一般非零。

取 \(H=\rho L/u,\ W=L^3/u\)。若 \(\tau W_0/H_0<0\) 则无实支。
否则用两种符号
\[
 L=\pm\sqrt{\tau W/H}/\sqrt K,\qquad u=\rho L/H,\qquad \gamma=g/u .
\]
顺次取
\((D/u^2,A/u^2,P/u^2,E/u,G_2/u^3,J_2/u^3)\)
在 \(\sqrt K=0\) 的首式，对 \((b,\gamma,a,w,H,W)\)
主元为 \(3,2,-y,2,1,5y/3\)。
按上述权界，各行解析，故各有一支。
\(k/u\to y/3,\ \Lambda/\rho\to1/2\)，两门守卫均非零。
\(Z\sim y L u^3\)。原列到 \((a,b,H,W,w,\gamma)\)
的反换元行列式 \(Lu^2/(2HW)\)，再改列到上述解序为奇置换。
行置换和除幂同 (6)，故
\(\nu=-\operatorname{sgn}(L H W)=-\operatorname{sgn}(L\tau)\)。

**正则性与复跑。** 每条新增实支已在非零主元和守卫处按 K 或 \(\sqrt K\)
作解析延拓，非零的 s 首项由 \(s-s_*=Z/k\) 读出，都是严格负幂。
故 s 对 K 的导数最终非零，允许各标签作外参时给出原图局部右逆。
一般性只需取文中有限多个真闭例外集的补。
在本目录以 python-flint 0.9.0 及 SymPy 运行
\(\texttt{python -B small_flags.py}\)，保留断言。
脚本导入相邻两次除法和小 K 首式，核权界、平衡分支的导数、
各轴首式及三个六次式的主元。实穷尽和局部定向推理见正文。
