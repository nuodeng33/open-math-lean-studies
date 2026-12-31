# 费马截面的整读数 I　所有偶维的一份显式中次闭链

**工作手证，尚需独立复核。** 本组三页的目标是让同一个不在复化几何余级一的中间型，在所有允许的截断长度 $p\le k\le 2p-1$ 上，使用余维 $O(d^k)$ 的光滑参数族使截断拉回为零。第 II 页证明最关键的拉回。第 III 页在 $k=m(p-1)$ 时用主线第 1285 份得到实际整虚类。所构造的是代数数定义的分次类，不是贝蒂有理霍奇类。

## 一　字符及对数形式

取 $n=2p\ge4$，令
$$
 X=(F=0)\subset\mathbf P^{n+1},\qquad
 F=\sum_{j=0}^{n+1}x_j^\ell,
 \qquad y_j=x_j^\ell .
$$
在 $\overline{\mathbb Q}$ 上工作。任选 $1\le b_j\le\ell-1$，满足 $\sum b_j=(p+1)\ell$。记 $\beta_j=b_j/\ell$，$x^b=\prod x_j^{b_j}$。用标准开覆盖 $U_i=(x_i\ne0)$，多重指标均递增。对非空 $J$ 写
$$
 \theta_J=\iota_E\bigwedge_{j\in J}d\log y_j,
 \qquad E=\sum y_j\partial_{y_j}.
$$
它是射影有理形式；在 $y_h=1$ 的图上若 $h\in J$，就是去掉 $h$ 后的有序楔乘乘 $(-1)^{\#\{j\in J:j<h\}}$。特别 $\theta_{\{h\}}=1$。

对 $|I|=q+1$、$0\le q\le p$，令 $J=I^c$，
$$
 h_I=\sum_{\substack{a_i\ge1\ (i\in I)\\ \sum_{i\in I}a_i=p+1}}
             \,\prod_{i\in I}
        \left(y_i^{-a_i}\prod_{r=1}^{a_i-1}(\beta_i-r)\right),
 \qquad
 v_I=(-1)^{\sum_{i\in I}i}x^b h_I\theta_J .
$$
将 $y_j=x_j^\ell$ 代回。所得形式的齐次权为零。尽管有对数，$x^b$ 抵消了每个 $j\in J$ 的一阶极点，故 $v_I$ 是 $U_I$ 上的正则 $(n-q)$ 形式。

## 二　核对逐项微分

用总微分 $D=\delta+(-1)^q d$，其中 $q$ 是 Čech 次数。则
$$
                   \xi_I=(-1)^{q(q-1)/2}v_I                              \tag{1}
$$
给出 $\mathbb H^n(X,\Omega_X^{\ge p})$ 的闭链。只需证 $dv_I=(\delta v)_I$，其中 $q=p+1$ 时把 $v_I$ 视作零。$q=0$ 由维数即可。

任选 $h\in J$，在 $y_h=1$ 上计算有理形式。对 $i\in I$，
$$
 d\log y_i\wedge\theta_J=
           (-1)^{\#\{j\in J:j<i\}+1}\theta_{J\cup\{i\}}.
$$
又有
$$
                       \sum_{i\in I} y_i d\log y_i\wedge\theta_J=0
$$
因为 $dF|_X=0$，$j\in J$ 的微分楔积均为零。把这个等式乘以 $x^b$，再乘总指数为 $p+2$ 的 $h_I$ 同式。固定 $i$，其指数至少为二的部分乘 $y_i$ 后正是对 $x^b h_I$ 取 $d\log y_i$ 方向微分的系数，因为最后一个因子是 $\beta_i-a_i$。其指数为一的部分恰给出 $x^b h_{I\setminus\{i\}}$。结合前述楔乘符号和 $(-1)^{\sum I}$ 即得 $dv_I=(\delta v)_I$。当 $|I|=p+2$ 时只有后一部分，正好给出 $\delta v=0$ 的端点。代回总微分即证 (1)。

## 三　不用假定留数归一化，直接证首项非零

取 $q=p$ 的项，在 $H^p(X,\Omega_X^p)$ 给出类 $e_b$。此时 $h_I=\prod_{i\in I}y_i^{-1}$。从
$$
 0\to\mathcal O_X(-p\ell)\to
 \Omega^1_{\mathbf P}|_X(-(p-1)\ell)\to\cdots\to
 \Omega^p_{\mathbf P}|_X\to\Omega_X^p\to0
$$
取连续连接映射。中间的微分都是楔乘 $dF$，按线丛标架理解。第 $t$ 级的环境提升，除统一正负号外，为
$$
        (-1)^{\sum I}x^b\theta_{I^c}\prod_{i\in I}y_i^{-1},
             \qquad |I|=p+1+t,\quad 0\le t\le p .
$$
确实它的形式次数为 $p-t$、齐次权为 $-t\ell$。对同式取 Čech 微分，若新的补集非空，在图 $y_h=1$ 上按第 2 节的楔乘公式，结果正是楔乘 $dF$ 后的下一级式，差一个总正负号。这里先在射影图上算，再限到 $X$ 上的环境余切丛，不能事先在 $\Omega_X^1$ 里把 $dF$ 置零。

最后一级是 $H^n(X,\mathcal O_X(-p\ell))$。再按超曲面短正合列取一次连接，最后的 Čech 差分给 $\sum y_i=F$，故所得类在
$H^{n+1}(\mathbf P^{n+1},\mathcal O(-(p+1)\ell))$ 中由
$$
                       \pm\prod_{j=0}^{n+1}x_j^{b_j-\ell}
$$
代表。每个指数严格为负，故这是非零标准单项式。特别 $e_b\ne0$。整个闭链均按 $(\mu_\ell)^{n+2}/\mu_\ell$ 的字符 $b$ 变换。

## 四　同一方向不在几何余级一

取奇素数 $\ell>n+1$。设
$$
 c=(1,\ldots,1,\ell-n-1),\qquad t=(\ell-1)/2,\qquad b_j=[tc_j]_\ell .
$$
方括号取 $1,\ldots,\ell-1$ 代表。因为 $p<(n+1)t/\ell<p+1$，恰有 $\sum b_j=(p+1)\ell$。若希望完全对称，也可更换成任一满足第 1 节且由某单位倍变成和为 $\ell$ 的字符。

以下说明有关字符在贝蒂中次群的维数。幂映射 $y_j=x_j^\ell$ 的底是 $\sum y_j=0$ 的 $\mathbf P^n$。给定全部坐标非零的字符，其推前特征片在删去 $n+2$ 张坐标超平面的开部是一阶局部系统，在其余处的茎全部为零，因为坐标稳定子上的字符非平凡。故该特征片的 Euler 数等于开部的紧支撑 Euler 数。用容斥
$$
 \sum_{j=0}^n(-1)^j\binom{n+2}{j}(n+1-j)=(-1)^n .
$$
中次以外由弱 Lefschetz 及对偶只有平凡表示，故这里的特征空间为一维。字符 $c$ 的线由单项式 $\prod x_i^{c_i-1}$ 给出的正则顶形式张成，这是伴随公式，其型为 $(n,0)$。字符 $b$ 的线由前三节的类给出，型为 $(p,p)$。

几何余级一是有理子霍奇结构，且在群作用下不变。若其复化含 $b$ 线，则有理表示必同时含 $c$ 线，违反余级一没有 $(n,0)$ 分量。因此
$$
                        e_b\notin N^1 H^n(X,\mathbb C).
$$
这里把分次嵌入复贝蒂中次群用的是纯霍奇分解。这个结论不要求把代数数定义的单项式识别成贝蒂有理类。
