# 任意很丰沛嵌入的法向有限阶分式　环境源核对

设 $X^n$ 光滑射影，$n=2p$，固定极化 $L$，用任一给定的很丰沛 $L^a$ 嵌入 $X\subset\mathbf P^M$。记 $I$ 为理想，$N^*=I/I^2$，$B=\mathcal O_X(-1)^{M+1}$，$E=B/N^*$。令 $H$ 是除子乘法 $c_1(L^a)$。下列均按代数数上的相对微分，复数上的相对版本相同。

## 一　有限分辨和次级满射

Euler 列给出 $0\to\Omega_X^1\to E\to\mathcal O_X\to0$，扩张类为 $H$，差一个符号。于是
$$
                  0\to\Omega_X^j\to\Lambda^j E\to\Omega_X^{j-1}\to0
$$
的连接为同一除子乘法。外幂上的公式可用两张图的局部分裂差直接核对。

对 $1\le j\le p$ 有
$$
       0\to\operatorname{Sym}^j N^*\to\cdots\to
                \Lambda^j B\to\Lambda^j E\to0 .
$$
所有中间项 $\operatorname{Sym}^{j-t}N^*\otimes\Lambda^t B$，$1\le t\le j$，在层上同调次数 $<n$ 全部消失。为去掉对称幂，用 $0\to\operatorname{Sym}^{j-t} N^*\to\operatorname{Sym}^{j-t}B\to\operatorname{Sym}^{j-t-1}B\otimes E\to\cdots\to\Lambda^{j-t}E\to0$，整体张量 $\Lambda^t B$。从去掉对称幂以后的第零项起，第 $b$ 项的两层过滤片为若干份 $\Omega_X^i\otimes\mathcal O_X(-(j-b))$，其中 $i\le b$，$j-b\ge t\ge1$。求原群 $H^q$ 时只需 $H^{q-b}(\Omega_X^i(b-j))$ 消失。因 $q-b+i<n$，Kodaira–Akizuki–Nakano 的负扭消失已经足够，无须提高 $a$。$M$ 增大只增加直和重复数。由分辨的连续连接，在 $i=n,n-1$ 分别得到单射、同构
$$
           H^{i-j}(\Lambda^j E)\to H^i(\operatorname{Sym}^jN^*).
$$
其中 $i=n$ 时最后一个中间项的 $H^n$ 可能非零，故未写满射。

因此
$$
 \delta_j:H^{n-j}(\Omega_X^j)\to H^n(\operatorname{Sym}^jN^*)
$$
的核正是 $H\cdot H^{n-j-1}(\Omega_X^{j-1})$。把 $n$ 换成 $n-1$ 时是满射，因为
$$
     H:H^{n-j-1}(\Omega_X^{j-1})\to H^{n-j}(\Omega_X^j)
$$
在总次数 $n-2$ 由硬 Lefschetz 单射。这里不需要任何标准猜想。

## 二　与真正形式完成相容

对 $\widehat\Omega^\bullet_{\mathbf P}$ 取
$$
            G_j^u= I^{\max(j-u,0)}\widehat\Omega^u_{\mathbf P}.
$$
层商 $G_j/G_{j+1}$ 是
$\operatorname{Sym}^{j-u}N^*\otimes\Omega_{\mathbf P}^u|_X$，$0\le u\le j$，箭头由法向一次微分楔乘给出。这是余法线列的外幂分辨，唯一上同调为第 $j$ 次的 $\Omega_X^j$。它映到第 1 节的分辨，最左端恒等、最右端为 $\Omega_X^j\to\Lambda^j E$，因为环境余切嵌入 Euler 的 $B$。微分若用普通对称幂或除幂两种约定，至多需要在各层按阶乘归一化。投到第零项恰为连续连接 $\delta_j$。整条完成复形及其各 $G_j$ 分别比较到 $\Omega_X^\bullet$ 与 $\Omega_X^{\ge j}$ 为拟同构，局部沿法向 Euler 收缩正权部分即可，或用逐层比较及完成。

对 $s=0,\dots,p$ 归纳证明
$$
                H^{n-1}_{dR}(X)\longrightarrow H^{n-1}(\mathcal O_{(s+1)X})
$$
满射。$s=0$ 由 Hodge 退化。已知 $s-1$ 时，先实现限制到 $sX$ 的值，其差从 $H^{n-1}(\operatorname{Sym}^s N^*)$ 来。按第 1 节次级满射和 Hodge 退化取 $F^s H^{n-1}_{dR}$ 校正即可。于是 $H^{n-1}(\mathcal O_{sX})$ 总能提升，故
$$
                  H^n(\operatorname{Sym}^sN^*)\hookrightarrow
                          H^n(\mathcal O_{(s+1)X})
$$
单射，而且它通过更厚层的分次计算没有混淆。若只需 $s=p$ 的读数，这一步已足够。

## 三　核和对偶像

实际有
$$
 \ker[H^n_{dR}(X)\longrightarrow H^n(\mathcal O_{(p+1)X})]
     =F^{p+1}+H\cdot H^{n-2}_{dR}(X).
$$
右侧第一项由消失阶，第二项由 Euler 类已在环境有正形式次数的代表，故投影到次数零时消失。反向逐次取最低非零分次 $j\le p$，其像为零迫该分次在第 1 节的 $\delta_j$ 核里。减去已知的 $H$ 倍后提高过滤，直到 $p+1$。

Serre 对偶得源
$$
  H^n(\mathcal O_{(p+1)X})^\vee
       =\Gamma\big(\mathcal Ext^{M-n}
                          (\mathcal O_{(p+1)X},K_{\mathbf P})\big).
$$
法向正则列的理想幂给 Cohen–Macaulay 厚层，可由各对称幂层归纳，故其余局部 Ext 消失。所得 Ext 层是顶支撑层中被 $I^{p+1}$ 杀掉的部分。局部以法向分式
$\prod t_i^{-1-a_i}$、$\sum a_i\le p$ 为基。投到 $H^n_{dR}(X)$ 对偶后由 Poincaré 对偶识别，像恰是 $F^p H^n_{dR}(X)_{\rm prim}$。特别只取首分次时，任何指定本原 $(p,p)$ 分次都能命中。这里没有证明这些分式会给出代数循环，也没有把某一条局部展开直接当成全局 Čech 支撑代表。
