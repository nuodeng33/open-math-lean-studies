# 10　去掉两枚曲面方向彼此正交与本原的条件

取 [07](./07-pencils.md) 同一张双平面 $S$ 与 $h^2=2$。现允许 $w,l\in h^\perp\subset H^2(S,\mathbb Z)$ 任意，$d,m\ge1$。使用
$$
 X=M(w,d),\qquad Y=M(l,m),\qquad
 \alpha=[\theta_X(0,l,0)/m],\qquad
 \beta=[\theta_Y(0,w,0)/d].
$$
即使 $[l/m]$ 的周期严格小于 $m$，仍取 Kummer 类 $l\bmod m$ 给出的 $\mu_m$ gerbe。目标 $X$ 也作同样处理。沿 $V=X_U\times_U Y_U$ 有
$$
                  4(\alpha\pm\beta)=0\quad\text{于 }\mathrm{Br}(V).
\tag{1}
$$
其中 $\pm$ 只取决于两侧的总符号约定。特别地 $m$ 为奇数时
$$
               \operatorname{ind}(\alpha)\mid 2d m^2 .
\tag{2}
$$
这里 $\operatorname{ind}$ 指代数函数域指数。没有把代数指数用霍奇指数的上界代替。

## 1　选择积分公式时为什么没有分母

固定一侧 $M=M(t,k)$。取任意 $r\in h^\perp$，不假设 $(r,t)=0$。完全沿用 [08 式 (2)](./08-transfer.md) 定义
$$
 R_M(r)=-p_{M*}(r\,c_2(F_M))\in H^2(M,\mathbb Z).
$$
则
$$
                  R_M(r)\mp\theta_M(0,r,0)\ \in\ \mathbb Z f_M .
\tag{3}
$$
这里 $f_M$ 为支撑态射的超平面类。不需要把任何一份单独的有理校正项认作整类。

将实用的低次计算展开。用一份两侧均解扭的辅助族，即在 $S,M$ 的两个 gerbe 上各取一份权负一的局部自由层，拉回并张在通用层上，然后下降。按两份辅助秩相除后，其拓扑陈特征为
$$
 \operatorname{ch}(F_M)\,
 (1+g_S+\cdots)(1+g_M+\cdots).
$$
这里 $g_S,g_M$ 是两边各自的有理二次类。若还用各辅助丛的归一化陈特征，它们也只改变各自一侧的修正因子。比较 [Yoshioka 的式 (3.19)–(3.20)](https://www.math.kobe-u.ac.jp/HOME/yoshioka/moduli.pdf#page=10) 中的归一化，以及 [Bayer–Macrì 定理 3.6 后完整 Mukai 同态的说明](https://arxiv.org/pdf/1301.6968#page=15)。这里用前者说明变换的乘法格式，模空间定理仍按 07 引用适用于秩零向量的后者。

对输入 $(0,r,0)$，取对偶给整体符号，换 $B$ 场坐标只可能额外增加 $S$ 上一个有理点类。首项为 $r$ 或 $-r$，没有秩项。因此推送至 $M$ 的二次分量时，因通用层秩零，决定性的四次项是
$$
        \operatorname{ch}_2(F_M)+(h+f_M)(g_S+g_M).
$$
全部高阶归一化因子都乘到零。与 $r$ 配对后，含 $g_M$ 的项乘 $(r,h)=0$，含 $g_S$ 的项只得 $(r,g_S) f_M$，输入的有理点类也仅给有理倍 $f_M$。另有 $p_{M*}(r(h+f_M)^2)=0$。主项即为 $R_M(r)$，从而 (3) 左边落在 $\mathbb Q f_M$。

这时仍在**完整的** $M$ 上。两项各自为整类，$f_M=\pm\theta_M(0,0,1)$ 由整等距本原。因此差已在 $\mathbb Z f_M$，证明 (3)。例如不能孤立地删去某个形如 $(r,t)/k$ 的有理系数。应把全部修正先合成上述整差。即使只保留这份整差的代数性，也已足够。

## 2　开集与降阶

沿用 08 的整数 Thom 计算，得 $R_M(r)|_{M_U}=p_*(a_Mr)$。在 $V$ 上用 $f_V$ 表示从 $|h|$ 拉来的超平面类。新的唯一曲面乘积为
$$
                   p_*(wl)=(w,l)f_V.
$$
这来自相对入射除子在 $S\times V$ 上的类 $h+f_V$。它是整代数类，上式在整上同调中成立。于是两份下降后的代数线丛取幂改为 $2d,2m$ 后，有

$$
\begin{aligned}
 p_*\big(c_1(A)c_1(B)\big)
  &=4dm\,p_*(ab)+4d R_X(l)+4m R_Y(w)\\
  &\quad +2dm(e_X+e_Y)+4(w,l) f_V .
\end{aligned}
\tag{4}
$$

先将 $f_V$ 项移到代数一侧，再把两份 $R$ 用 (3) 改成 Mukai 整类，相差的整除子也同时移到代数一侧。整体减模 $dm$，按 Kummer 序列得到 (1)。

若 $m$ 奇，取 $4j\equiv1\bmod m$，得到 $\alpha=\mp4j\beta$ 于 $V$，这里无需 $d$ 奇。若 $d$ 偶，式右实际阶整除 $d/\gcd(d,4)$。$Y$ 仍有整除子 $D_Y$，取 $y=(m,l,0)$ 的像或按 07 的约定把 $l$ 改号。
即使 $y$ 非本原，也不影响
$$
              D_Y^2 f_Y^2=2m^2.
$$
所以 [09](./09-attainment.md) 对闭点逐个用 de Jong 定理的证明仍成立，得到 (2)。若 $\alpha$ 的周期等于 $m$，因 $m$ 奇，按指数的素因子约束还能写成
$$
        \operatorname{ind}(\alpha)\mid m^2 d_{(m)},\qquad
        d_{(m)}=\prod_{p\mid m} p^{v_p(d)} .
\tag{5}
$$

## 3　固定 $U(5)$ 上的五端

回到 $w=e_2,\ d=5$，故 $N_X=U(5)$。设 $m$ 奇且五整除 $m$。对 $b\in H^2(X,\mathbb Z)$ 满足
$$
                    (b,N_X)\subseteq5\mathbb Z,\qquad
                    Q(b)\not\equiv0\bmod5
$$
的任一周期 $m$ 类 $[b/m]$，有
$$
                   i_H=i_{\rm alg}=5m^2 .
$$
确实，将 $b$ 经 $\theta_X^{-1}$ 写为 $(R,l,s)\in v^\perp$。与 $x=(0,0,1)$ 的配对是 $-R$，故 $5\mid R$。减去 $R/5$ 倍的代数向量 $(5,\pm w,0)$，再扣去 $s x$，就得到 $(0,l',0)$，其中 $l'\perp h$。减去除子不改 Brauer 类。由 (5) 得上界，因 $N_X$ 模五全迷向，式首两项条件在改变代表后保留。由 [05](./05-unified.md) 得下界。按 09 第二节还可将这个秩在全局实现为代数扭曲向量丛。
