# 53　七处的最后一个平方类

沿 [42](./42-two-values.md) 的记号。设 X 为复射影 $K3^{[2]}$ 型，超越有理霍奇自同态的自伴部分全为标量。若 $\rho\ge4$，且 $\alpha=[b/7^a]$ 精确阶 $7^a>1$ 满足
$$
                q(Z,n)=Q(Zb+n)\bmod7
               \quad\text{在}\quad V=\mathbb F_7\oplus N/7N
               \quad\text{上不恒零},
\tag{1}
$$
则 $A_\alpha=T_\alpha$。特别地，当 $\rho\ge11$ 时七幂扭曲无条件整满射。

结合 [51](./51-eleven.md)，得到 $\rho\ge11$ 时**任意周期**的加强
$$
         \boxed{\quad T_\alpha/A_\alpha\text{ 是循环群，阶整除 }24.\quad}
\tag{2}
$$
以下在原四维簇上给出直接证明，另外单独核验希尔伯特平方的标量读数。

## 1　把模七的指定方向完整抬起

写 $m=7^a$，$b'=2b+m\delta$。对满足 $q(Z,n)=3$ 的任一向量，能在 [49](./49-square-action.md) 的 M 中取
$$
 D=(2m t,t b'+n_0,k),\quad t\text{ 为正奇数},\quad
        n_0\in2N,\quad 2\mid k,\quad
        (2t,n_0)\equiv(Z,n)\bmod7,\qquad Q(D)=3 .
\tag{3}
$$
这里必须保持整条指定方向。仅知道 M 中某处存在一枚平方六的向量不够。

按[第 907 份](../907-一枚负平方何时能在同余条件下整体实现.md)改靶值。先取 $(t,n_0)\equiv(Z/2,n)\bmod7$。沿两项同时伸缩，$Q(tb'+n_0)$ 的导数为 $6\bmod7$。若 $Z\ne0$，逐位提到模 m 且 $7\nmid t$。若 $Z=0$，指定 $t=7$，只动 $n_0$ 即可提到模 $7m$，因为沿 n 伸缩仍有导数六。记这两种情形中 $\nu_7(t)=j=0,1$。

保持刚得到的 $t\bmod 7^j m$，取 t 为正奇数，避开三及 $\det N$ 中除七外的全部奇素因子。对每一 $\ell\mid t/7^j$，N 模 $\ell$ 至少有一个非退化二面，故表示非零值三。在该表示方向导数为六，可提到模 $\ell^{\nu_\ell(t)}$。用中国剩余定理取 $n_0$，同时满足这些条件、上述七进条件及在 $2N$ 中。因 $tb'+n_0\equiv\delta\bmod2L$，半平方自动是 $-1\equiv3\bmod4$。由此
$$
                  4m t\mid Q(t b'+n_0)-3 .
$$
取 $k=(Q(t b'+n_0)-3)/(2m t)$ 即为 (3)。D 模二恰是环境特征方向，所以能调用 [52](./52-cubic.md)。

## 2　张满低次坐标

在 [29 第一节](./29-projective.md) 的局部记号下，低次坐标为
$$
    \big(\operatorname{ch}(\xi)e^{-B}\big)_{\le4}
                   =(m^2 z,\ m H,\ S+c C),\quad B=b/m.
$$
对 [52 式 (1)](./52-cubic.md) 实现的 $5\pi(D^2)$，先按 49 式 (1) 消去 $B_*=B+\delta/2$ 的平移，D 成为 $(2m t,n_0,k')$。令 $r=2mt$。由 49 式 (2) 及 $\sqrt{\operatorname{td}X}=1+C/8+\cdots$，
$$
             (m^2 z,mH,S+cC)
        =\big(10r^2,\ 10r n_0,\ 5n_0^2-(3+10r^2/8)C\big).
\tag{4}
$$
特别地
$$
                    (z,H,S)\equiv10 (Z^2,Zn,n^2/2)\pmod7 .
\tag{5}
$$

若 q 的秩至少二，42 已给出结论。若秩一，其非零值恰取一个平方类。七处 $-5/4\equiv4$ 与 $3$ 是不同平方类，前者已由 42 处理。后者任选 $q(e)=3$，则所有 $e+w$ 令 $w\in\operatorname{rad}q$ 都可代入 (5)。因 $10$ 在七处可逆，杀掉这些输入的线性泛函对应一枚在所有 $e+w$ 上为零的齐次二次式。它关于 w 次数至多二，在七元域上必为零多项式。将 e 的系数齐次化，知原式为零。这给出 $(z,H,S)$ 的全部模七坐标。

由单位子式可在七局部精确调完这三项。余下 c 满足 $m\mid10c$，故可由 $mC$ 调完。高两次用[第 867 份](../867-用同扭系数逐层补齐六次与八次.md)补齐。其它素数处直接去掉扭曲。这证明了 (1) 下的结论。

秩十一以上，$\mathbb F_7\bar b+\bar N$ 维数至少十二，因周期精确。二十三维非退化空间上全迷向维数至多十一，故 (1) 自动。逐素数与 51 合并得到 (2)。若 $\rho=2,3$，$N_\mathbb Q$ 表示三且 $|\mathcal I_7(M)|\ge 2$，因 (3) 保留 $(D,f)\equiv2\bmod4$，按 52 末段，同样适用 (1)。

## 3　用希尔伯特平方上的标量再验一次

这是独立的系数检验。设 $X=S_0^{[2]}$，取半例外方向 $\delta$，B 取自 $S_0$。记
$$
  \widetilde Z=\operatorname{Bl}_\Delta(S_0\times S_0)
       \xrightarrow{\rho_0} S_0\times S_0,\qquad
        q_0:\widetilde Z\longrightarrow X
$$
为吹起和二次商，E 为例外除子，$\mu$ 为曲面二次类的自然提升。写
$$
             D=(r,\mu(y)+d\delta,k),\quad
             n_0=\mu(y-rB)+(d-r/2)\delta,\quad d'=d-r/2 ,
$$
其中 $\mu(y-rB)$ 为有理除子。使用 [HodgeAlternative 06](../HodgeAlternative/06-symmetric.md) 的超越标量 $\lambda$，从 $\rho_{0!}q_0^\ast\xi$ 解扭后测试。

两侧各一次二次超越输入只看总次数四。曲面除子间的外积不贡献。$q_0^\ast\delta=E$，$\rho_{0*}E^2=-[\Delta]$，故 $\delta^2$ 的贡献为负一。而
$$
        C=(2/5)(\mu(q_{S_0}^\vee)-\delta^2/2)
$$
的贡献为 $(2/5)(2+1/2)=1$，其中第一项把两个槽都展开，$q_{S_0}^\vee$ 表示二次交型的逆张量。
相对 Todd 一次项为 $-E/2$，二次项推下为零，后者由 $\rho_{0!}\mathcal O=\mathcal O$ 及 GRR 得到。因而由 (4)
$$
              \lambda=-5(d')^2-3-10r^2/8+5r d'
                      =-5(d-r)^2-3 .
$$
在 q 秩一时活跃的一维可取 $\bar\delta$，其正交补在根基上。$7\mid r$ 且 $Q(D)=3$，故 $-d^2\equiv3\bmod7$。于是 $\lambda\equiv12\bmod7$，确为单位。这个检验也说明为何只从有限个有序支撑的收缩中看不到七处单位，不能据此排除全部代数来源。
