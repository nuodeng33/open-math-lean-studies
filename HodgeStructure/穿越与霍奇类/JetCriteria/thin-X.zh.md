# 稀薄余维独审（十）距中间余维平方根时，代数份额的高斯上界

沿 [九](./thin-IX.zh.md) 的**实权分支**。写 $J|V_j=j$，$D=\dim V$。取固定 $0<\epsilon<d$，假设 $2p/n\in[\epsilon,2d-\epsilon]$。取 $t>0$ 使 $tF'/F=2p/n$，故 $t$ 在一份正的紧区间内。则
\[
 b_{n,p}/h_{n,p}\ll_{X,\epsilon} n^{-1/2},\qquad
 a_{n,p}/h_{n,p}\ll_{X,\epsilon}
       \exp\!\left(-c_\epsilon (nd-2p)^2/n\right)
                      \quad(2p\le nd).                               \tag{1}
\]
若 $(nd-2p)/\sqrt n\to x\in\mathbf R$，记 $\Phi$ 为标准正态分布函数，则
\[
 \limsup \frac{a_{n,p}}{h_{n,p}}\le\Phi(-c_A x),\qquad
 c_A=\frac{-\operatorname{Cov}_1(J,A)}
             {\operatorname{Var}_1 J
               \sqrt{\operatorname{Var}_1 A
                    -\operatorname{Cov}_1(J,A)^2/\operatorname{Var}_1 J}}>0 .
                                                                    \tag{2}
\]
这里方差和协方差按单个位置的共同特征向量计算，足标 $t$ 给每个向量概率 $t^j/F(t)$，足标 $1$ 即等概率。(2) 是对上界的极限，未断言实际循环总能达到。

## 一、保留权变量的系数

记 $m=\dim H+1$，
\[
  f_{t,u}(g,z)=
   \frac{\operatorname{tr}(g z^J t^J e^{uA})}{F(t)},\qquad
  I_n(t,u)=\int_{H\times S^1}z^{-2p}f_{t,u}(g,z)^n\,dg\,dz
\]
取概率 Haar 测度，允许 $u$ 为复数。令 $w$ 按 $e_{n,p}$ 在霍奇空间上带重数等概率分布，则
\[
  I_n(t,0)=\frac{t^{2p} h_{n,p}}{F(t)^n},\qquad
  \mathbf E e^{u w}=I_n(t,u)/I_n(t,0).
\]
若 $u$ 实且在固定紧区间，将 $f_{t,u}$ 再除以 $M(t,u)=f_{t,u}(1,1)>0$，其绝对值至多一。等号逼迫 $g z^J$ 为标量；因 $V_0$ 固定，只能为单位。又极化向量在 $V_2$，所以 $z^2=1$。此核有限，各点角相位 $z^{-2p}=1$，所有局部贡献相同。

在单位元李代数坐标 $g=e^T,z=e^{i\theta}$ 下，绝对值的对数二次项为
\[
 -\tfrac12\left(
 \frac{\operatorname{tr}(T^*T t^J e^{uA})}{F(t)M(t,u)}
                   +\operatorname{Var}_{t,u}(J)\theta^2\right).
\]
此处概率再按 $e^{uA}$ 倾斜并正规化。无混合项，因为 $H$ 在 $J,A$ 的每个共同特征空间上迹实，故李代数迹为零。
二次型一致负定，核外任一固定紧补上严格小于峰值。$u=0$ 时一次项 $i\theta \mathbf E_t J$ 在取 $n$ 次幂后恰被指定相位抵掉，二次项实。将核附近变量按 $n^{-1/2}$ 缩放后，由高斯控制和紧性得到
\[
            I_n(t,0)\asymp n^{-m/2},\qquad
   \int |f_{t,u}|^n\ll n^{-m/2}M(t,u)^n \quad(u\text{ 实}).          \tag{3}
\]
这些界对所有所取 $t$ 一致。特别地，后式取 $u=0$ 时允许把积分幂数换成任意 $\ge n/2$。

## 二、零权与单侧尾部

设 $T_A$ 为 $e^{isA}$ 所生成的一参数紧环面的闭包。它与 $H\times S^1$ 的作用交换。将上节的积分再对 $T_A$ 平均，正好只留下加法权零项，这对不可公度的实权仍成立。新紧群在 $V$ 上的像维数至少 $m+1$。否则 $iA$ 在 $\operatorname{Lie}H+\mathbf R iJ$ 内。在最上次取迹给 $iJ$ 的系数零，因为 $A$ 在第零次及最高次均零，而在首次非零次的迹又不为零。新群仍固定单位向量，故同样的高斯绝对值估计在其像群上给 $O(n^{-(m+1)/2})$。代入九的零权界即得 (1) 第一式。

对 $2p\le nd$ 有 $t\le1$。在所取紧区间内 $\mu(t)\gg 1-t\gg d-2p/n$。第一步由九 (1) 中各低次的非负迹和至少一项严格正，第二步由 $\partial_{\log t}\mathbf E_t J=\operatorname{Var}_t J$。取 $u=-c\mu(t)$，$c>0$ 充分小，由 $\log M(t,u)=u\mu(t)+O(u^2)$ 及 (3) 得
\[
 \mathbf P(w\le0)\le\mathbf E e^{u w}\ll e^{-c' n\mu(t)^2}.
\]
这给 (1) 第二式。

## 三、平方根过渡

设 $(nd-2p)/\sqrt n\to x$，于是 $t\to1$。用 $u=iv/\sqrt n$，其中 $v$ 为任一固定实数。在 $I_n$ 中乘入 $e^{-iv\sqrt n\mu(t)}$ 后，取局部变量 $(T,\theta)=(B,b)/\sqrt n$，指数的二次主项为
\[
    -\tfrac12\left(\frac{\operatorname{tr} B^*B}{D}
                           +\operatorname{Var}_1(bJ+vA)\right).
\]
其余项在有界 $(B,b)$ 上一致趋零。局部高斯控制仍然成立，因为 $(J,A)$ 的协方差正定。若 $A$ 权为 $J$ 的仿射函数，由零次与最高次迫使它恒零。故未缩放的三个变量 $(T,\theta,\operatorname{Im} u)$ 上绝对值的对数二次项整体负定。核外则由 $u\to0$ 保留严格间距。

积分除以 $I_n(t,0)$，对 $b$ 配方，得 $(w-n\mu(t))/\sqrt n$ 的特征函数逐点趋于
\[
 \exp(-v^2\sigma^2/2),\qquad
 \sigma^2=\operatorname{Var}_1 A-
              \operatorname{Cov}_1(J,A)^2/\operatorname{Var}_1 J .
\]
又
\[
 \sqrt n\mu(t)\longrightarrow
                    -x\operatorname{Cov}_1(J,A)/\operatorname{Var}_1 J.
\]
由九 (1) 逐项配对互补次数得 $\operatorname{Cov}_1(J,A)<0$。应用特征函数连续性定理及正态分布无原子，$\mathbf P(w\le0)\to\Phi(-c_A x)$。这证明 (2)。

加总全部余维时无需角度变量。权分布关于零对称，零权份额仍为 $O_X(n^{-1/2})$，故非正权份额为 $1/2+O_X(n^{-1/2})$。单看这个加总推论，主册 924 和互补配对已经足够。这里新的定量内容在于单一位置的偏移。
