# 去掉所有大扭转和任意框架，驻定曲线只用七阶线性矩阵

工作手证。沿 [XXXII](./rank-slope-XXXII.zh.md) 及 normal/general/157、172、173。以下甚至不需要 $\dim X\ge3$。取原始十四层丛 $P$，$w^{14}=0$，及其幂零自同态 $M$。设 $C_p(P,M)=-w e$，$\mathcal H=P_2\oplus P_5$。本页直接把普通读数 $e$ 模代数类变成一张驻定曲线的相对读数。驻定指其在零点的一阶限制带有给定常值识别。

## 一　七阶矩阵与常值丛的线性满射

用 157 第 1 节的 $A,v,B,d,g$。由所列矩阵可见
$$
    d^2=0,\qquad v d=0,\qquad
    [d,A]=-Bv,\qquad BA=AB,\qquad [g,A]=vB .
$$
写
$$
         W_*=\begin{pmatrix}A&0\\v&A\end{pmatrix},
         \qquad L_x=(1-xd,\ -xB).
$$
直接有 $L_x W_*=A L_x$。$L_x$ 在整个多项式环上满，核为
$$
   y\longmapsto\binom{x(1+xd)B y}{y}.
$$
因 $vd=0$，核上的作用就是
$$
            A_x=A+xvB=A+x[g,A],\qquad A_x^7=0.                    \tag{1}
$$
取末一式可用 $W_*^7=0$ 限制到核。由此得到一份短正合列，其首项依赖 $x$，另两项为常值模。

取 $x=s\tau$，其中 $s$ 是曲线变量、$\tau$ 另为不定元。用各矩阵作 $w$，与 $P$ 在 $\mathbb C[w]/w^{14}$ 上张量，再取 $\tau-1\otimes M$ 的余核并沿 $\tau$ 推前。张量正合，因 $P$ 在厚层上局部自由。取余核仍保正合，因最右端 $\tau-M(A)$ 单射。所有余核均支撑于 $\tau$ 的有限厚度上。得到 $X\times\mathbb A^1_s$ 上短正合列
$$
     0\longrightarrow\mathcal H_s\longrightarrow
       I_0[s]\xrightarrow{\ \ell_s\ }B_0[s]\longrightarrow0,        \tag{2}
$$
其中 $I_0=(\mathbb C^{14},W_*)\otimes_w P$、$B_0=(\mathbb C^7,A)\otimes_wP$，而
$$
 \begin{aligned}
   \ell_s&=(1,0)-s M(A)(d,B),\\
   \mathcal H_s
     &=\operatorname{coker}\left(\tau-1\otimes M:
         (\mathbb C[s,\tau]^7,A_{s\tau})\otimes_w P
           \longrightarrow(\mathbb C[s,\tau]^7,A_{s\tau})\otimes_w P\right)
 \end{aligned}
$$
末式略去推前。虽然 $M(A_{s\tau})$ 可能含 $\tau$ 高次，仍由 (2) 知 $\mathcal H_s$ 是整条仿射线上的丛。模 $s^2$，$1+s\tau g$ 把 $A$ 共轭到 $A_{s\tau}$，给出
$\mathcal H_s|_{s^2=0}\simeq\mathcal H[s]/s^2$。

## 二　恰好是扭层驻定曲线的核

在 157 的 $k=2$ 情形补长后，记新增的高扭丛为 $W$，短正合列如 XXXII (2)。按 172 的记号，$K=B_0\oplus W,\ I=I_0$。$f:I_0\to K$ 的第一投影就是 $(1,0)$。又 172 的 $V=Af+fB$（该页字母只在此式使用）内禀地等于双数算子平方除以双数参数后，在 $I_0\to K$ 上的诱导箭头。

确实约化矩阵为 $n'$，在任一局部平凡化中把算子写为 $n'+tT$。则
$$
                      U^2/t=n'T+Tn'.
$$
它经 $I_0\to K$ 分解，因 $n'Tn'=0$；分块即给出 172 的 $V$。第一投影忽略新增的 $W$，在 157 的局部基下由 $nD'+D'n=nD'$ 算得为 $M(A)(d,B)$。这里 $n$ 将 $K_0$ 平移至 $K_1$，$D'=M(W_0)D$，故先取 $D$ 的首行块 $(d,B)$ 再以 $M(A)$ 作用。于是
$$
                        \operatorname{pr}_{B_0}(f-sV)=\ell_s .
$$
因 $\ell_s$ 在整条仿射线上满，用它消去第一投影后，
$$
      [I_0[s]\xrightarrow{f-sV}(B_0\oplus W)[s]]
              \simeq [\mathcal H_s\longrightarrow W[s]].           \tag{3}
$$
此式在复形范畴的准同构由右向左按包含给出。$W$ 只是常值丛。

在 $D_0=(s^2=0)$ 上，172 的余核平凡化 $\tau_0$ 限到 $W$ 的代表就是常值商 $W\to Q$，因为 157 的算子在新增直和项 $W$ 上整层为零，故 172 的 $h|_W=0$。可选用保持 $W$ 的光滑分裂来计算 $h$。因此 (3) 右侧的核 $\mathcal H_s$ 带有一份识别，使其到 $W[s]$ 的箭头模 $s^2$ 恰为常值包含。

## 三　在相对读数中只留下 $\mathcal H_s$

将 $\mathcal H_s$ 在 $\mathbf P^1$ 上取任一完美延拓 $\overline{\mathcal H}$。例如取相干延拓，因总空间光滑即为完美。按 170 的同伦纤维记号，在 $s=0$ 的一阶邻域取上述识别。对任何消去全部代数类的互补 $(\dim X-p,\dim X-p)$ 复泛函 $\lambda$，有
$$
     \boxed{\qquad
         \Theta(\overline{\mathcal H},\mathcal H,\mathrm{id}_{D_0})
                       =\pm\partial(\lambda(e)\,ds).
             \qquad}                                               \tag{4}
$$
这里 $\mathrm{id}_{D_0}$ 指给定平凡化，$\partial$ 单射。事实上在仿射开部 (3) 给出严格的三角及相容的一阶识别。173 的扭层由 172 确知相对读数，减去常值 $W$ 的零读数即得 (4)，开部外的差由 171 的局部化落在有限点支撑，读数恒零。

改变平凡化亦不影响 (4)。两份识别若在零点一致，差为 $\mathcal H$ 上的 $1+sT$，其一次读数为 $C_p(\mathcal H,T)\,ds$。$T$ 为普通丛自同态，此类必为复代数。确实特征多项式在连通射影簇上恒定，按广义特征空间及幂零核旗过滤，普通迹只留下特征值乘各部分陈特征。过滤中出现的相干层在光滑 $X$ 上完美，可用可加性。零阶若有常值换基，亦无 $ds$ 项。因此可直接采用 (1) 的显式共轭平凡化。

从而若 $\mathcal H_s$ 的生成框架曲线提升到射影 Quot 的约化半正规化后仍一阶静止，则由 170 的论证，(4) 对全部互补有理霍奇检验为零，贝蒂有理的 $e$ 即为代数。只需这一根曲线的条件，不必要求整张 Quot 在该点半正规。另一方面，(1) 的一阶共轭只在一阶邻域上成立。把它误用作半正规化上的驻定性会直接跳过待证的存在问题。
