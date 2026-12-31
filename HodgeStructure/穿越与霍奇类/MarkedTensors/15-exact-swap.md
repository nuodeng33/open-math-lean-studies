# 把九条边改成原始类，整换表对任意极化成立

**手证。** [第 05 份](./05-torsion-cancel.md)消掉了 $d$ 倍的差表。若 $d$ 偶，这一直没有控制差表本身。本页给出差表的真实整留数等式，并算出最低单位根阶。结果对所有 $d$ 成立。还可看出，在普通循环的模数问题中，全对角线表比纯二次表更省整精度。

## 一　精确换表

沿用[第 04 份](./04-two-quotients.md)的 $S,X,U,j$ 和 $h^2=g p,\ g=2d$。在整 Chow 群中取 $p$ 为 Beauville–Voisin 规范点类，可用有理曲线上一点。定义
$$
   G=\Delta-p1-1p,\qquad B=\Delta-2(p1+1p).
$$
对 $a\in A=H^2(S,\mathbb Z)$，写 $t_N(a)=\beta_N(\widetilde a_N)$，有限提升和相容单位根 $\epsilon_N$ 如[第 10 份](./10-graph-support.md)。记 $m_a=(a,h)$。由曲面有限比较有
$$
       h t_N(a)=m_a\epsilon_N p,\quad
       k t_{kN}(a)=t_N(a),\quad Nt_N(a)=0 .
$$
取同一个 $a$ 用于每份匹配，记 $\xi_\Delta(a),\xi_G(a)$ 为把 $t_2(a)$ 放在单点，其余十对用 $\Delta$ 或 $G$，求和后限制到 $U$。定义普通表
$$
 O_B=\sum_{i,j<k,M}p_i1_j h_k \prod_{ab\in M} B_{ab}
$$
其中 $i,j,k$ 互异，$M$ 匹配余下十八处。则
$$
  \boxed{\quad
    \xi_\Delta(a)-\xi_G(a)
      = m_a\,\epsilon_{2d}\,j^*O_B
       \quad\text{于 }\mathrm{CH}^{22}(U,1).
     \quad}                                                     \tag{1}
$$
当 $m_a$ 偶时右边为零。当 $m_a$ 奇时，(1) 的值阶恰为二，但将它表示成代数循环乘二幂阶单位根，最低允许的根阶是 $2^{1+v_2(d)}$。下界即使允许加任意 $\ker\rho$ 也不变。第一节的等式自身没有加核。

## 二　逐项证整系数等式

由 [Beauville–Voisin 命题 1.6(a)](https://arxiv.org/pdf/math/0111146#page=3)，$\Delta_* h=h p+p h$ 成立于整 Chow。另有 $\Delta_*p=pp$。于是每一对都满足
$$
 (h_1+h_2)B=0,\qquad
            \big(d(p_1+p_2)+h_1 h_2\big)B=0.                   \tag{2}
$$
后式中对角线的贡献是 $2d\,pp+2d\,pp$，修正贡献是 $-4d\,pp$，无需从被二杀推出为零。这正是改用 $B$ 的作用。

对下列三处表，默认余下九对**全部**使用 $B$，按所有位置和匹配求和。取 $t=t_g(a)$，先在 $X$ 计算。记 $\sum_{<}$ 为 $i,j,k$ 互异且 $j<k$，$\sum_{\ne}$ 为三者有序互异。置
$$
 \begin{array}{lll}
 C_t=\sum_{<}t_i1_j1_k,&D_t=\sum_{<}t_i1_jh_k,&
 M_t=\sum_{<}t_i h_j h_k,\\
 R_t=\sum_{\ne}t_i p_j1_k,&
 E_p=\sum_{<}p_i1_j1_k,& R_p=\sum_{\ne}p_i1_jh_k .
 \end{array}
$$
令 $T=d\sum p_i+\sum_{i<j}h_i h_j$，故 $2T=H^2$。由 (2)，乘 $H$ 或 $T$ 后只剩三处自由位置。用 $p t=0$、$gt=0$，得到
$$
  T C_t=dR_t+m_a\epsilon_g R_p+M_t,\qquad
  H E_p=R_p,\qquad H D_t=m_a\epsilon_g O_B+M_t .                \tag{3}
$$
在 $U$ 上 $H=0$，$T$ 被二杀，而 $C_t$ 可除二，只要用 $t_{2g}(a)$ 代替 $t_g(a)$。故 $j^*(T C_t)=0$。由 (3)
$$
                  d j^*R_t=m_a\epsilon_g j^*O_B.
$$
左边的输入是 $dt_g(a)=t_2(a)$，此时才把 $B$ 模二换成 $\Delta$。如[第 05 份第一节](./05-torsion-cancel.md)展开 $\Delta-G$，两条以上点边的重数含偶阶乘，恰得 (1)。

## 三　给出一份整周期，下界与上界相同

取 $m_a$ 奇。按[第 13 份](./13-all-probes.md)在最后十八处输入互相正交的九对，每对交数为一，都在 $W$ 中。前三槽用 $x_i=e_i,\ y_i=f_i$，乘法表 $x_i^2=y_i^2=0,\ x_i y_i=p_i$。在这三槽取
$$
          \lambda_3=(x_1-x_2)(x_3-dy_1)(y_2-y_3).
$$
分别与 $x_1+x_2,\ x_3+d y_1,\ d(y_2+y_3)$ 相消，故 $\lambda_3$ 与后十八处输入的外积 $\lambda$ 被 $H$ 消去。其对偶整周期可从 $U$ 提升。

对差表的贝蒂原像，点、单位只能在前三处出现。若单点在后十八处，第三个未占用的前槽要与 $W$ 配对，给零。故贝蒂原像与 $\lambda$ 的配对模二只剩
$$
 \int_{S^3}\lambda_3\sum_{\ne} a_i p_j1_k
                   \equiv m_a \pmod2 .
$$
确实 $v\in W$ 无贡献，$a=\alpha h+\beta f+v$ 中 $\beta\equiv m_a\bmod2$。有
$$
 \int_{S^3}\lambda_3\sum_{\ne} f_i p_j1_k=-1,\qquad
 \int_{S^3}\lambda_3\, p_i1_j h_k=\pm d
$$
第二式符号随置换交替，六项总和为零。均可由平方零表逐项展开。故差表读数在这个周期上等于 $1/2$，特别地不为零。

每份余维二十一整代数类对 $\lambda$ 的读数均为 $d$ 的倍数。实际对完整射影整霍奇类也如此。先由特殊正交不变性，在后十八处收缩后，前三槽的 $p,1,\text{二次}$ 型仅能留下 $p,1,h$ 排列的整倍。因为若余下一枚本原输入，则共十九个本原槽，没有不变量，且 $h$ 本原。三个槽各二次的部分，在 $\langle h,z\rangle$ 上只可能有 $hhh$ 和 $hzz$ 各排列的有理线性组合。带一枚 $z$ 时仍只有十九个本原槽，三枚 $z$ 时行列式有重复输入。$hzz$ 及 $hhh$ 都是三槽 $H$ 的有理倍，前者显然，后者用
$$
  3h_1h_2h_3=(h_1+h_2+h_3)
                 \left(\sum_{i<j}h_i h_j-g\sum_i p_i\right).
$$
故三个槽各二次的部分与 $\lambda$ 配对为零。开集循环取闭包即可。

若只用阶至多 $2^b$ 的二幂阶根，必须有 $2^{b-1}\in d\,\mathbb Z+2^b\mathbb Z$，故 $b\ge 1+v_2(d)$。由 (1)，取 $2d$ 阶根的二主部分就达到该值，因为左边已被二杀。这给出最低根阶，与行列式的代数性无关。

## 四　整贝蒂格上的加强

在单除子开补上把 $j^*$ 省略。记 $F_\Delta(a)$、$F_G(a)$ 是把 $t_2(a)$ 换成整二次输入 $a$ 的两份贝蒂表，$P$、$E=(D+P)/2$、$\Pi=E+d\nu-B_2$ 如[第 04 份](./04-two-quotients.md)。则
$$
 \boxed{\quad
         d F_\Delta(f)\equiv -E+P-B_2+O_B
              \pmod{2d\,H^{42}(U,\mathbb Z)} .
     \quad}                                                     \tag{4}
$$
在 (3) 中将 $t$ 换为 $f$，$m_a\epsilon_g$ 换为一，第三式多出 $g\sum_{<} f_i1_j p_k$，故
$$
                         d R_f\equiv O_B+T C_f\pmod g .
$$
这里 $j^*(T C_f)=\Pi$ 由[第 05 份第二节](./05-torsion-cancel.md)，因为换 $B$ 与 $\Delta$ 差偶数倍，$j^*T$ 被二杀。又 $F_\Delta(f)\equiv \nu+R_f\bmod 2$，而 $g\nu=-D$ 在开补成立。因此 $d\nu+\Pi=E+g\nu-B_2=-E+P-B_2$，即 (4)。

对 $v\in W$ 则有 $F_\Delta(v)\equiv0\bmod2$ 于 $U$。在完整积的模二上同调，乘 $H$ 是平方零微分。每槽是 $1\mapsto h,\ f\mapsto p$ 两对以及零微分的 $W$。$F_\Delta(v)$ 被 $H$ 消掉，因为 $hv=0$ 且对角两端贡献相同。它在 $W^{\otimes21}$ 的投影为零，因二十维辛空间中二十一个位置的单点匹配交替和为零，亦可按[第 13 份第四节](./13-all-probes.md)计重复。因此它在完整积上是 $H$ 的边界。限制到 $U$ 后为零。

## 五　普通代数循环的精确测试

对[任意独立输入表](./14-independent.md)，现在每一对改放全对角线 $\Delta$。全部全二次探针不变，所以仍必须满足该页的共同二挠条件。对于 $m=21,s=1$，模 $N$ 的普通代数循环条件精确如下。

* $N$ 奇时每一份都在 $NL$。
* $N=2t$ 时每一份在 $L/NL$ 里等于同一 $t(\beta f+v)$，且
$$
                         \gcd(N,dI)\mid t\beta .                  \tag{5}
$$

必要性在共同条件后再用[第 04 份第三节](./04-two-quotients.md)的有序周期。全二次项对 $F_\Delta(f)$ 模二读一，且全部代数类的读数整除于 $d I$。若 $I=0$，该读数为零。充分性由第四节，$t F_\Delta(v)$ 已模 $N$ 为零。$\beta$ 奇且 (5) 成立时，$I\ne0$ 且 $v_2(t)\ge v_2(d I)$。令 $r$ 为奇数使得 $d I\mid rt$。将 (4) 乘 $rt/d$。其 $E$ 系数是 $I$ 的倍数，故可用整代数循环实现。误差为 $2rt$ 倍。$rt F_\Delta(f)$ 与 $t F_\Delta(f)$ 模 $N$ 相同，得到所求。$\beta$ 偶时自动成立。

比较[第 13 份第五节](./13-all-probes.md)，全对角表在保留原整上同调挠时，已经与纯二次表模掉原挠后的条件相同。由 (1)，可除系数下[第 14 份](./14-independent.md)的核分类也原样适用于全对角表。特别地，对任意 $d$，第 504 份的原始全对角测试可直接用 $\beta_2$ 在 $(a,h)$ 奇的同一份曲面输入上施行。它能否成为代数常数表加读数核，仍然取决于 $D$ 的有理代数性。
