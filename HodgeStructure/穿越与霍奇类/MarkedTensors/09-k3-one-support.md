# 同一张 K3 上的非劈开输入可以在一张光滑支撑上消为常数

本篇不要求 $S$ 上任何新的霍奇猜想。取固定的皮卡数一 K3 曲面 $S$，原始丰沛极化 $h$，$h^2=2d$。这次将[六维例子](./08-unbounded-on-sixfold.md)中的椭圆曲面换回第 504 份的真实输入类型。证明有额外一条结论。**在发生精度损失的每个素数处，整份曲面 Brauer 群的该主部在支撑的函数域上仍然单射。** 这是一次确实发生的整消去，没有在支撑上把输入先劈开。

## 一　固定输入，改变一个整数

以 $e,f$ 为双曲基，$h=e+d f$，$z=e-d f$，如第 83 份。因此 $f h=p$ 在整上同调中等于点类，$(z,h)=0$，$(z,f)=1$。取 $X=S\times(\mathbb P^1)^4$，四个射影点类写作 $a,b,c,w$。给定任意 $q\ge1$，选 $L\ge1$ 使 $M h$ 很丰沛，其中 $M=2q L$。置
$$
  H=Mh+a+b+q(c+w),\quad R=a(c+w)+qcw,\quad
  P=a-b+q(c+w),\quad \Gamma=R+hc,\quad Z=p(c-LP).
$$
$X$、$h$ 和 $f$ 对全部 $q$ 都固定。$H$ 本原且很丰沛。下文的点 $p$ 在 Chow 群中取 $S$ 上任一点。

存在一张光滑不可约余维二子簇 $i:W\hookrightarrow X$。令 $Y$ 为与 $W$ 横截的一般光滑 $|H|$ 成员，$j:U=X\setminus Y\hookrightarrow X$。则

* $j^*[W]=j^*\Gamma$ 在整 Chow 群中成立。
* 记 $\pi:W\to S$ 为投影。若 $\ell\mid 2q$，$\operatorname{Br}(S)\{\ell\}\to\operatorname{Br}(\mathbb C(W))\{\ell\}$ 为单射。
* 对任意素数幂 $N$，令 $t_N(f)=\beta_N(\widetilde f_N)$ 是由 $f$ 经权二有限比较给出的曲面输入。若 $\epsilon_N=\{\exp(2\pi\mathrm i/N)\}$，则实际有
$$
   \boxed{\quad j^* i_* \pi^*t_N(f)=\epsilon_N\,j^*Z
             \quad\text{于 }\mathrm{CH}^4(U,1),\qquad
                   \text{阶恰为 }N .\quad}                      \tag{1}
$$
* $F=j^*(f[W])\in H^6(U,\mathbb Z)$，则 $F$ 与 $j^*Z$ 有理相等。对任意素数 $\ell$ 和 $s\ge1$，使 $\ell^j F\bmod\ell^{j+s}$ 由普通代数循环模该数给出的最低 $j$，恰为 $v_\ell(2q)$。在这句话里 $j$ 只表示升阶数。

## 二　先造支撑并检验不能劈开

把 $b$ 所在的因子丢开得到 $X_0=S\times(\mathbb P^1)^3$，令 $L_0=Mh+a+q(c+w)$。此时 $\Gamma$ 来自 $X_0$，由 $ac,aw,cw,hc$ 的整循环组合给出。在 Picard 秩一情形可直接用 $h$ 的整除子代表。即使另用很丰沛除子的差也不改变下述计算。

按[前页第五节](./08-unbounded-on-sixfold.md)取相反的结构层虚类、大扭全局生成核及 $r-1$ 份一般截面。得到光滑不可约三维簇 $W_0\subset X_0$，整 Chow 类为
$$
                  [W_0]=\Gamma+D L_0^2,\quad
                    D=\binom r2 t^2\ge0.
$$
这里 $t$ 为充分大的正整数。维数仍为五，所以核维至少二的坏层依旧完全避开。令 $W=W_0\times\mathbb P^1_b$。因 $L_0=H-b$，在开补上 $L_0^2=0$，得到第一条。

在完整 $X$ 上沿 $S$ 投影有
$$
                      \pi_*\,i^*(b w)=1+2qD .
$$
右端表示这个整数倍的 $S$ 基本类。直接取 $ab c w$ 的系数就得到上式。特别地 $\pi$ 支配。若一个 $\ell^s$ 扭 Brauer 类在 $\mathbb C(W)$ 劈开，由光滑整簇上 Brauer 群到函数域的单射及 Kummer 正合列，其有限二次原像在 $W$ 来自一份除子。将这份除子乘 $i^*(b w)$ 并推回 $S$，投影公式说明原 Brauer 类乘 $1+2qD$ 已为零。$\ell\mid 2q$ 时这是单位，证明单射。光滑情形的单射可见 [Grothendieck 纯性在此处所需的版本](https://arxiv.org/pdf/1310.8005#page=5)。

这个证明不要求所有素数同时避开 $1+2qD$。对于事先指定的有限多个额外素数，使 $t$ 为它们的倍数即可。

## 三　为何不用劈开

曲面上的有限比较给出 $h\widetilde f_N=\tau_N p$。于是
$$
            ht_N(f)=\epsilon_N p,\qquad t_N(f)=2q\, t_{2qN}(f).
$$
后式可使用任意整模数的有限比较，按素数分解并取相容单位根。也可只在 $\ell$ 主部做：先升到 $N\ell^{v_\ell(2q)}$，再乘 $2q/\ell^{v_\ell(2q)}$ 在该模数下的逆元。系数约化的连接公式是[第一份第三节](./01-bockstein-pfaffian.md)用过的那一条。

投影公式把 (1) 左端化为 $\Gamma\,t_N(f)$ 在开补上的限制。用
$$
                   2qR=(H-Mh)P .
$$
于是
$$
\begin{aligned}
       j^*(R\,t_N(f))
         &=j^*((H-Mh)P\,t_{2qN}(f))\\
         &=-M\,\epsilon_{2qN}\, j^*(pP)
          =-L\,\epsilon_N\, j^*(pP).
\end{aligned}
$$
另有 $hc\, t_N(f)=\epsilon_N pc$，证得 (1)。这里消去的是实际 $\mathrm{CH}^4(U,1)$ 的整关系，而非仅在普通有限系数上给一张匹配表。按 Gersten 表述，任取左右的有理函数闭表，其差是整 $K_2^M$ 留数。没有给这些左端符号列出具体方程。

若要直接从第 505 份的两条椭圆正规化曲线及其有理函数出发，在其二次极化与一般性假设下，记已有二挠输入为 $t$，取 $a_0$ 为其相应的有限二次原像的任一整提升。$m_0=(a_0,h)$ 为奇数。此处允许一般的 $N$ 级 $a_0$ 输入，右端只须整体乘 $m_0$，因为 $h\widetilde a_{0,N}=m_0\tau_N p$。在第 505 份使用的 $N=2$ 上 $m_0$ 的影响消失；精度结论在二处也完全相同，因 $(z,a_0)\equiv(h,a_0)\bmod 2$。

## 四　整周期与精确提升代价

六次整类
$$
  \lambda=\left(ab-\frac M2 h(a+b)+\frac{M^2}{2}h^2\right)(c-w)
$$
被 $H$ 消去，直接展开即可。它与 $Z$ 的交数为 $-1$，因为 $P$ 只有 $c+w$ 的项可能与 $c-w$ 一起贡献该位置，却恰好被消去。与[六维例子第三节](./08-unbounded-on-sixfold.md)相同，这给出提升到开补的整周期和读数，证明 (1) 的阶恰为 $N$。

在 $U$ 上
$$
  F-j^*Z=j^*(fR+L p P),\qquad 2q(F-j^*Z)=0                     \tag{2}
$$
由 (3) 所用的同一乘法式及 $hf=p$ 直接可得。为取下界，把 $H^6(X,\mathbb Z)$ 中 $S$ 的二次项与 $z$ 配对，再读
$$
    \psi(ac)=1,\quad \psi(bc)=-1,\quad\psi(ab)=-q,
          \qquad\psi(aw)=\psi(bw)=\psi(cw)=0 .
$$
该读数在 $H H^4(X)$ 上被 $2q$ 整除，证明与[前页第四节](./08-unbounded-on-sixfold.md)相同。全部代数项均被消去，目标 $f\Gamma$ 读一。所以 $F$ 在上同调模代数像的商中给出阶 $2q$ 的直和因子。由 (2) 得到所说的全精度结论。

## 五　对原题的边界

这里 $F-j^*Z$ 由同一份整系数乘法强制成为挠。整消去时正是这份乘法与曲面上相容提升同时使用。原二十一次积的最后一项尚无这样的式子。这里的 $S$ 只用一次，因而没有把有理行列式的任何非零分量放入已解集合。
