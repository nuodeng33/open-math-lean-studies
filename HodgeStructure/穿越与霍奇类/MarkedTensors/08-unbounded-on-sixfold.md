# 固定六维，整关系已经成立，普通循环仍可晚任意多层

这里给一个**无条件构造**。每份例子使用一张固定的光滑不可约四维支撑与一次固定曲面输入。改变模数时不更换支撑。闭包光滑射影六维簇保持相同，改变极化和删去的光滑截面。精度的差别可以任意大。

## 一　结论

取非 CM 复椭圆曲线 $E$ 和 $S=E^2$。在 $E$ 上选定一次整辛基 $\alpha,\delta$，$\alpha\delta=[0]$。在 $S$ 上取
$$
 x=\alpha_1\delta_1,\quad y=\alpha_2\delta_2,\quad p=xy,
 \qquad v=\delta_1\alpha_2,\quad
 z=\alpha_1\delta_2+\delta_1\alpha_2,\quad f=y+v .
$$
于是 $xv=yv=0$，$\int_S zv=1$，$z$ 与全部除子类正交。最后一条也可由[第二份第四节的非 CM 论证](./02-triangle-open.md)看出。两个因子的一次交叉项中，只有 $\alpha_1\delta_2-\delta_1\alpha_2$ 是有理不变量。$z$ 与这个向量的配对为零。

固定六维簇 $X=S\times(\mathbb P^1)^4$。四个射影直线的点类记为 $a,b,c,d$。任选 $q\ge1,\ M\ge3$，令
$$
 H=M(x+y)+a+b+q(c+d),\qquad
             j:U=X\setminus Y\hookrightarrow X,\quad Y\in|H|
$$
为光滑一般成员。$H$ 是本原很丰沛整极化。记
$$
        R=a(c+d)+qcd,\qquad
        \Gamma=R+xc,\qquad Z=yR+pc.
$$
存在一张光滑不可约四维子簇 $i:W\hookrightarrow X$，使 $Y$ 可与之横截，且
$$
                    j^*[W]=j^*\Gamma\quad\text{于 }\mathrm{CH}^2(U).
$$
取投影 $W\to S$，用同一份类 $f$。置 $F=j^*([W]\cdot f)$，是开补的六次整上同调类。对 $N=\ell^s$ 任意素数幂，$\widetilde f_N$ 是 $f$ 模 $N$ 的权二次数二动机提升，$\epsilon_N=\{\exp(2\pi\mathrm i/N)\}$。则

1. 在真正的整高阶 Chow 群中，
$$
    \beta_N\!\left(j^*([W]\cdot\widetilde f_N)\right)
           =\epsilon_N\, j^* Z\quad\text{于 }\mathrm{CH}^4(U,1),
      \qquad \text{阶恰为 }N .                                   \tag{1}
$$
左边也等于将曲面上的 $\beta_N\widetilde f_N$ 拉到 $W$ 后推到 $X$ 再限制到 $U$。特例 $N=2$ 是一份非零、已消为常数表的三面问题，无需在读数核内另选。

2. 在
$$
            H^6(U,\mathbb Z)/\operatorname{cl}\mathrm{CH}^3(U)
$$
中，$F$ 生成一个阶恰为 $2q$ 的直和因子。更具体地，对任意正整数 $N$ 和任意整数 $b_0$，$b_0 F$ 模 $N$ 是普通代数循环类的充要条件为
$$
                         \gcd(N,2q)\mid b_0.                      \tag{2}
$$
所以对任意 $s\ge1$，使 $\ell^jF$ 能模 $\ell^{j+s}$ 直接由普通代数循环给出的最小 $j$ 为 $v_\ell(2q)$。例如 $q=2^{k-1}$ 时恰为 $k$。换成任意给定奇素数可取 $q=\ell^k$。

3. $F$ 和 $j^*Z$ 在有理上同调中完全相等。这些例子来自开补的整挠，并不提供一般有理霍奇猜想的反例，也不预言同一张固定 $U$ 上会出现无界的升阶。

## 二　一行乘法，同时解释可行性和失效

置 $L_0=a+b+q(c+d)$。在整 Chow 群中
$$
       2q R=L_0\big(a-b+q(c+d)\big).                              \tag{3}
$$
这是由 $a^2=b^2=c^2=d^2=0$ 得到。令 $A_N=\beta_N(\widetilde v_N)$。因 $xv=yv=0$，曲面上权三次数四的有限比较给 $x\widetilde v_N=y\widetilde v_N=0$。故 $xA_N=yA_N=0$。同时 $A_N$ 可被 $2q$ 整除，且可取的原像仍由 $x,y$ 消去。确切地说，令 $u=\ell^{v_\ell(2q)}$，则 $A_N=u A_{uN}$。乘上 $2q/u$ 的模 $uN$ 逆元即可。

由于 $j^*L_0=-M j^*(x+y)$，(3) 给 $j^*(R A_N)=0$，这里真正用了一份更高精度代表。又 $\widetilde f_N=\tau_N y+\widetilde v_N$，其中 $\tau_N$ 是点上权一次数零的有限生成元。故 (1) 左边恰为
$$
             j^*((R+xc)(\epsilon_N y+A_N))=\epsilon_N j^*Z.
$$
同一计算在普通整上同调给出
$$
                 F=j^*Z+j^*(R v),\qquad 2q\,j^*(R v)=0 .           \tag{4}
$$
所以有理实现与整连接的实现同时成立，剩下只问有限精度中这枚挠类是否会被别的代数循环吸收。

## 三　为什么整连接确实有阶 $N$

在 $X$ 上取六次整类
$$
                 \lambda=(M x-a)(M y-b)(c-d).
$$
因各因子与 $H$ 的相应部分乘积为零，$H\lambda=0$。它与 $Z$ 的交数为 $-1$。其中 $R(c-d)=0$，只有 $pc$ 这一项贡献。由整弱 Lefschetz，$H_4(Y,\mathbb Z)\to H_4(X,\mathbb Z)$ 是同构，所以 $\lambda$ 的对偶整周期从 $U$ 提升。有限系数读数在这份周期上为 $-1\bmod N$，在可除系数下阶恰为 $N$。开补只删光滑除子，$H^6$ 的权上界为七，扭转四后权严格为负，故[第一份第二节](./01-bockstein-pfaffian.md)的整连接读数适用，得 (1) 所称的阶。

## 四　一个能排除所有其它代数循环的读数

将 $H^6(X,\mathbb Z)$ 投到 $S$ 上二次、四条射影直线上总共四次的部分，在 $S$ 上与 $z$ 配对。所得为 $ab,ac,ad,bc,bd,cd$ 的整线性组合。再取
$$
         \psi(ac)=1,\qquad \psi(bc)=-1,\qquad \psi(ab)=-q,
         \qquad \psi(ad)=\psi(bd)=\psi(cd)=0 .
$$
记复合整读数为 $\varphi$。代数循环在第一次投影的每一项都留下 $S$ 上的有理除子类，故被消掉。这也由射影丛公式直接得到。$H H^4(X,\mathbb Z)$ 中来自 $M(x+y)$ 的项都不贡献。其余只需检验以下四列
$$
   \left(\psi(L_0a),\psi(L_0 b),\psi(L_0 c),\psi(L_0d)\right)
                         =(0,-2q,0,0).
$$
又 $\psi(R)=1$。故 $\varphi$ 模 $2q$ 消去全部 $H H^4$ 与射影代数类，送 $\Gamma f$ 至一。弱 Lefschetz 识别 $\ker j^*=H H^4$，余项嵌入 $H^5(Y,\mathbb Z)$，后者因 $H_4(Y)$ 无挠而无挠。正如[两张商表](./04-two-quotients.md)，可以将读数延拓到开补。所有开补代数循环都可取闭包，故得到所需商群到 $\mathbb Z/(2q)$ 的同态，$F$ 送一。结合 (4) 就给出直和因子及 (2)。不要求 $\varphi$ 自身来自代数类。

## 五　为什么可以真的只有一张光滑支撑

以下构造依赖于 $q,M$，不依赖于 $N$。先把 $E$ 的第二份丢开，在五维簇 $X_0=E\times(\mathbb P^1)^4$ 上取很丰沛类 $L=Mx+L_0$。$\Gamma=ac+ad+qcd+xc$ 来自 $X_0$。它是光滑余维二完整交的带重数和。取这些完整交的结构层，按相反数相加给 $K_0(X_0)$ 中秩零的 $\gamma$。有 $c_1(\gamma)=0,\ c_2(\gamma)=\Gamma$，可分别由两项 Koszul 分解直接得到整 Chow 等式。

将 $\gamma$ 写成向量丛差 $[P]-[Q]$。取 $L^{-b_0}$ 的 $r$ 份直和到 $Q$ 的满射，核与 $P$ 相加，再扭以 $L^{b_0+t}$，得到实际秩 $r$ 向量丛 $\mathcal F$。可预先使 $r\ge3$，之后取 $t$ 充分大。有
$$
    [\mathcal F]=r[L^t]+\gamma[L^{b_0+t}],\qquad
        c_2(\mathcal F)=\binom r2 t^2 L^2+\Gamma .
$$
取 $r-1$ 个一般截面。核维至少二的矩阵条件余维为六，大于五，由整体生成保证处处避开。相关点集因此同构于 $X_0\times\mathbb P^{r-2}$ 中一般线性组合的零点簇。它是 $\mathcal F\boxtimes\mathcal O(1)$ 的一般零点簇，光滑、维三。推前顶陈类即上述 $c_2$，其与 $L^3$ 交数为正，故非空。

连通性可直接算。Koszul 分解中第 $j>0$ 项为 $\bigwedge^j\mathcal F^\vee\boxtimes\mathcal O(-j)$。由 Serre 对偶和充分大扭转，第一因子只能有第五次上同调。第二因子只能有第 $r-2$ 次。故非零总次数至少 $5+r-2-r=3$，给出零点簇的整体函数仅常数。光滑连通即不可约。

将所得三维簇与 $E$ 的第二份作积得到 $W$。最后选一般 $Y$ 与其横截。在 $U$ 上，$L=H-My$ 等于 $-My$，其平方在整 Chow 群中为零，所以 $j^*[W]=j^*\Gamma$。这也说明为何增加的完全交项绝不影响上文任何一个模数。
