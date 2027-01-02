# 在两份截面之差上实际使用超平面分拆和两次吹起

继续 [494](./494-contact-Chern.md)。用相同的 $Q,Q',B,I,W,K$，取
$$
          X=\{[v:a:b]\in\mathbf P(V\oplus\mathbf C^2):ab=q'(v)\},
 \qquad D=\{([v:a:b],[y])\in X\times Q:B_q(v,y)=0\}.
$$
仍记 $z_+,z_-$ 为 $v=0$ 的两点，$b=0$ 对应 $z_+$。如 [493](./493-contact-elliptic.md) 第一节，$D$ 光滑，维数 $4r+1$。还是 Fano，因为按伴随
$$
             -K_D=(2r+1)h_X+(2r-1)h_Q .
$$
这里 $h_X,h_Q$ 是两侧超平面类的限制。$D$ 有理，因为在 $a\ne0$ 取 $a=1$，余下 $b$ 由方程决定，得 $Q$ 上的向量丛 $W$。

**实际对应。** 存在两份整系数代数对应，给
$$
 \mathrm{CH}_{r-1}(B)\ \xrightarrow{\ U\ }\
               \mathrm{CH}_{2r}(D)\ \xrightarrow{\ V_0\ }\
                                       \mathrm{CH}_{r-1}(B)
$$
满足
$$
 \begin{aligned}
  U(\eta|_B)&=[z_+\times Q]-[z_-\times Q]=:\delta,\\
  V_0(\delta)&=\eta|_B .
 \end{aligned}                                                       \tag{1}
$$
下文对两箭头同调一次统一号。特别两类在整 Chow 群中的阶**完全相同**，且 Betti 类皆为零。

## 一　同一个图的两个中心

令 $A=\mathbf P_Q(\mathcal O\oplus W)$，坐标 $[a:v]$。从 $D$ 忘去 $b$ 的有理投影给
$$
     D\xleftarrow{\ p\ }\widetilde D\xrightarrow{\ t\ }A,
  \qquad \widetilde D=
          \operatorname{Bl}_{z_-\times Q}D
          =\operatorname{Bl}_{I}A .
$$
这里 $I$ 在 $A$ 中由 $a=q'(v)=0$ 定义，为光滑余维二子簇。前一吹起正是投影图闭包，因为基理想由 $a,v$ 生成；在 $b=1$ 的图上可以用 $v$ 作相对坐标。后一等式在 $a\ne0$ 为同构。在 $A$ 的一份 $v$ 坐标归一为一的图中，用 $\lambda$ 记由 $[a:v]$ 到 $[\lambda a:\lambda v:b]$ 的共同倍率。方程为
$$
                             a b=\lambda q'(v)
                  \qquad ([\lambda:b]\in\mathbf P^1).
$$
这正是 $(a,q'(v))$ 的吹起图。$a,q'(v)$ 为正则列，所取闭包没有额外分量。

$p$ 的例外 $E$ 为 $M=\mathbf P_Q(W)$，$t$ 在其上给到 $A$ 的超平面 $a=0$ 的同构。$t$ 的例外 $G$ 是 $I$ 上的射影直线丛，记 $j:G\hookrightarrow\widetilde D,\ \pi:G\to I$，与 $E$ 沿一份截面 $I$ 横交，由上述图 $b=1$ 中的 $\lambda=0,\ q'(v)=0$ 可见。

## 二　不产生分母的转移

写 $Z_\pm=z_\pm\times Q$，及 $\gamma=p^*[Z_-]$。因 $Z_-$ 在 $D$ 中的法丛为 $W$，吹起的过剩相交公式给
$$
                        \gamma=(E\hookrightarrow\widetilde D)_*K .
$$
用的是 $E$ 在吹起中的法丛 $\mathcal O_M(-\ell)$。取 $\xi=c_1(\mathcal O_A(1))$，其在 $M$ 上限制为 $\ell$。故
$$
 t_*\gamma=\xi\sum_{j'=0}^{2r}(-h)^{j'}\xi^{2r-j'}
        =c_{2r+1}(W\otimes\mathcal O_A(1))
        =[\{v=0\}\subset A].
$$
最后一项为该丛的自然投影截面 $v$ 的零点类。此截面零点避开 $I$，故 $t^*t_*\gamma=p^*[Z_+]$。另一方面由第一节的横交
$$
                         \pi_*j^!\gamma= K|_I.
$$
对光滑余维二中心的整 Chow 吹起分拆，
$$
             \gamma=t^*t_*\gamma-j_*\pi^*\pi_*j^!\gamma .
$$
确实去掉 $t^*t_*\gamma$ 后为例外项，按吹起公式仅剩 $j_*\pi^*$ 一档，$\pi_*j^!j_*\pi^*=-1$ 给回系数。见 Fulton《Intersection Theory》第 6.7 节的吹起公式与第 6.3 节的过剩相交公式。

于是按 $p$ 推下，得到
$$
               \delta=p_*j_*\pi^*(K|_I),\qquad
                    -\pi_*j^!p^*\delta=K|_I .
$$
第二式用 $p^*[Z_+]$ 与 $G$ 不交。再由 494 (2) 及主册 1765 的 $R_I T_I=1$，取
$$
          U=\pm p_*j_*\pi^* T_I,\qquad
                 V_0=\mp R_I\pi_*j^!p^*
$$
即得 (1)。这些都是整系数对应，因各簇光滑射影，且 $R_I$ 可用主册 1765 实际通用支撑操作，亦见主册 1766 的末段。

$B$ 上 $\eta|_B$ 的 Betti 类为零。确实光滑奇维完全交的 $H^{2r-2}$ 由超平面幂生成，又 $\eta h=0$。用 Poincaré 对偶与 $[B]=2h$ 检查即可。因此 $\delta$ 的 Betti 类亦零。下一份会把这组整等式送到光滑曲线的两点差上。
