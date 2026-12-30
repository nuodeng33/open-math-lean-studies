# 55　半平方为偶数的格上，校正后的配对可以再除一枚二

令 $X=S^{[2]}$，S 为复射影 K3 曲面，$\rho(X)\ge5$。假设超越有理霍奇自同态的自伴部分全为标量。先取二幂周期 $m=2^s>1$ 的扭曲 $\alpha=[\mu(b/m)]$。记曲面的同扭 Mukai 代数格为
$$
 P=\{(mZ,Zb+n,k):Z,k\in\mathbb Z,\ n\in\operatorname{NS}(S)\},
 \qquad P^0=\{u\in P: Q(u)\equiv0\bmod2\}.
$$
若 $(P,P)$ 中有奇值，用 [50](./50-anisotropic-plane.md) 便已整满射。下设全偶，故 $P^0$ 是子格，令
$$
                     F(u,w)=(u,w)+Q(u)Q(w),\qquad
               g=\nu_2\gcd\{F(u,w):u,w\in P^0\}\ge1 .
$$
则
$$
 \boxed{\quad |T_\alpha/A_\alpha|\ \Big|\
     2^{\min\{s-1,\ 3,\ g-1,\ \min_{d\in Q(P)\bmod8}e(d)\}} .\quad}
\tag{1}
$$
这里 e 是 [44 式 (4)](./44-two-bridge.md) 的表。新的一项是 $g-1$。特别地，若曲面本身就有两枚半平方为偶数、互相配对为二模四的整除子，**任一二幂扭曲**均整满射。不要求除二后的二元型有非零模二迷向向量。

## 1　把有序读数写成扩展格的一枚线性泛函

采用 [49](./49-square-action.md) 的坐标，取 $B=\mu(b/m)$。因 m 偶，$M=\mathbb Z\delta\perp P$，这里把 $\delta$ 也写作 $(0,\delta,0)$。令
$$
      l(r,\mu(x)+d\delta,k)=d-r,\qquad
              l^2(uv)=l(u)l(v).
$$
若 $A\in\operatorname{Sym}^2 M_\mathbb Q$，令 $\xi=\mathcal V_X^{-1}\pi(A)$，则 [HodgeAlternative 06](../HodgeAlternative/06-symmetric.md) 的有序超越标量是
$$
                \lambda(\xi)=-\operatorname{tr}(A)/10-l^2(A).
\tag{2}
$$
这是有理线性等式，未声称任意 $\xi$ 是整代数。只须核对 $A=u^2,\ u=(r,\mu(x)+d\delta,k)$。同 [53 第三节](./53-seven.md)，解扭后的秩为 $2r^2$、一陈半例外系数为 $2rd'$，其中 $d'=d-r/2$。二陈特征有 $\delta^2$ 系数 $(d')^2$、C 系数 $-\operatorname{tr}(A)/10-r^2/4$，余项都含曲面除子。故总标量为
$$
    -\operatorname{tr}(A)/10-r^2/4-(d')^2+rd'
              =-\operatorname{tr}(A)/10-(d-r)^2.
$$
末项 $rd'$ 是吹起的相对 Todd 一次修正。

## 2　选一枚新的半例外根

只须考虑 $1\le g\le3$ 且 $s>g$，因为已有对角给出的 $s-1$ 与单点法给出的三。取 $U_0,W\in P^0$ 满足 $\nu_2 F(U_0,W)=g$。这里 F 无须双线性。$g$ 有限，例如在 $2(m,b,0)$ 与 $(0,0,1)$ 上取值 $-2m$。在 $g\ge2$ 的情况下，对任意这样的向量对都有 $4\mid(U_0,W)$，因半平方均偶。

可以选择
$$
      U\equiv U_0\bmod 16P,\qquad d\equiv1\bmod4,\qquad
                    d^2=1+4Q(U) .
\tag{3}
$$
事实上，写 $U_0=(mZ_0,Z_0 b+n_0,k_0)$。先取正整数 $Z\equiv Z_0\bmod16$，令 $Z'$ 为其奇部。取 $n\equiv n_0\bmod16\operatorname{NS}(S)$ 且 $n\equiv0\bmod Z'\operatorname{NS}(S)$。因 $Q(Zb+n)-mZ k_0$ 偶，在二进整数中有一枚一模四的单位 d 满足
$$
                 d^2=1+4\big(Q(Zb+n)-mZ k_0\big).
$$
近似到模 $2^{s+\nu_2(Z)+6}$，另要求 $d\equiv1\bmod Z'$，得普通整数 d。于是
$$
         k=\frac{1+4Q(Zb+n)-d^2}{4mZ}
                  \quad\text{为整数且}\quad k\equiv k_0\bmod16 .
$$
取 $U=(mZ,Zb+n,k)$ 得 (3)。

置
$$
     a=(U,W),\quad D=d\delta+2U,\quad V=a\delta+dW,\qquad
                       j=Q(V)=d^2 Q(W)-a^2 .
$$
则 D 是特征方向的负根，且与 V 正交。因此 [54 式 (1)](./54-half-square.md) 直接提供一枚整代数虚类。用 (2) 读得
$$
                     2\lambda=
        l(V)\big(l(D)-l(V)\big)+j\,\frac{l(D)^2-1}4 .
\tag{4}
$$
这里 $l(D)$ 奇，所以后项为整数，左边的二保留了半个对称平方的系数。

## 3　模十六的末步

因 $l(D)=d-2r_U,\ l(V)=a-dr_W$，其中 $r_U,r_W$ 被 m 整除，
$$
       2\lambda\equiv a(d-a)+j Q(U)
             =F(U,W)+a(d-1)-a^2(1+Q(U))+4Q(U)^2Q(W)\pmod m .
\tag{5}
$$
若 $g=1$，三个误差项均被四整除。若 $g=2,3$，$4\mid a$，故三项都被十六整除。因 $g<s,\ g\le3$，且 $F(U,W)\equiv F(U_0,W)\bmod16$，故 $\nu_2(\lambda)=g-1$。结合 [HodgeAlternative 06](../HodgeAlternative/06-symmetric.md) 的标量理想结论即证 (1)。

特别地，在 $P^0$ 上配对有值为二模四时，$Q(u)Q(w)$ 自动被四整除，所以 $g=1$。若 P 本身有奇配对，则改用开头的 [50](./50-anisotropic-plane.md)。这就得到第一节前的全二幂结论。以上仅为存在性上界，未声称商实际非零。

## 4　移到希尔伯特平方之前也可以检验

若 [44](./44-two-bridge.md) 给出一枚实际特征负根 $D_0$，在其正交格 $P=M\cap D_0^\perp$ 的二进化中就可计算 (1) 里的 $g-1$、三和 e 这三种上界。理由是该篇式 (5) 已将 P 在二处识别为终点曲面的同扭 Mukai 格，核与双有理交换保持整商。若终点的二分量平凡或仅二阶，直接用该处已有满射，不需计算 g。其余情况若 $s\le g$，则由该终点上的对角给出 $s-1\le g-1$，所以在起点计算 g 时无需预知终点的精确周期。计算 g 可截断到四，只需把两个 P 坐标变量都限制在模十六的格中。
