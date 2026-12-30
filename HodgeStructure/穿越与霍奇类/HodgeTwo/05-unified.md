# 05　周期分支表与交叉核验

令 $X$ 为复射影 $K3^{[2]}$ 型四维簇，记号见 [01](./01-lattice.md)，只要求 $\operatorname{End}_{\rm Hdg}(T_\mathbb Q)=\mathbb Q$ 和 $\mathrm{rk}\,T\ge3$。对精确周期为 $m$ 的 $[b/m]$ 记
$$
h=\min\{k>0:k(b,T)\subseteq m\mathbb Z\}.
$$
$h\mid m\mid2h$，后一个整除式来自 $T$ 本原、$2L^\vee\subset L$。定义 $\nu_5$ 如下，所列条件全满足时取五，其他情况取一
$$
 5\mid m,\qquad (N,N)\subseteq5\mathbb Z,\quad(b,N)\subseteq5\mathbb Z,
 \qquad Q(b)\not\equiv0\bmod5.
\tag{1}
$$
则**全部分支**中的霍奇 K 指数都为
$$
 \boxed{i_H=h^2\,\nu_2\,\nu_5.}
\tag{2}
$$
计算 $\nu_2$ 按下表。横线表示模二。

| 分支 | $h$ | $\nu_2$ |
| --- | --- | --- |
| $m$ 奇 | $m$ | 一 |
| $m$ 偶且 $\bar\delta\in\bar N$ | $m$ | [03 式 (2)](./03-count.md) 成立则二，否则一 |
| $m$ 偶且 $\bar\delta\notin\bar N$，$\bar b\notin\bar\delta+\bar N$ | $m$ | 二 |
| $m$ 偶且 $\bar\delta\notin\bar N$，$\bar b\in\bar\delta+\bar N$ | $m/2$ | $h$ 奇时二，$h$ 偶时 [04 式 (1)](./04-hidden-count.md) 成立则二，否则一 |

表中 $\nu_2$ 相对于 $h^2$ 计算。例如最后一行 $m=4$ 时，二进部分可以是四或八，不能用 $m^2$ 乘整数覆盖两种结果。条件 (1) 在改变代表 $b\mapsto b+n+mx$ 时不变，因只有前面的整除条件成立时才需检测平方。以下给出与主卷第 854–856 份相互独立的核验。

## 一　四次标量如何并表

当 $\bar\delta\in\bar N$，直接用 01 式 (4)，得到五整除 $\lambda_0$ 恰当且仅当 $(N,N)$ 全被五整除。二端由 03 判定。

当 $\bar\delta\notin\bar N$，乘法映射 $L\to N^\vee,\ x\mapsto(x,-)|_N$ 在所有素数处满，二处用 $\bar N$ 避开 $\bar L$ 的根基。对 $K=S+c\Theta\in H^4_\mathbb Z\cap H^{2,2}$，$\Theta=q^\vee$，$S\in\mathrm{Sym}^2N_\mathbb Q$。先由 $(T,L)$ 生成单位理想，得 $\lambda(K)$ 整。映射
$$
(x,y)\mapsto \int Kxy-\lambda(K)(x,y)
$$
经 $N^\vee$ 分解，因满射而整。用 $y_\delta(x)$ 测得其对角偶，因为 $(\delta,N)$ 偶，标量部分也整。因此 $S\in\mathrm{Sym}^2N$。于是 $25c,45c/2$ 整，后一项由配 $s_\delta$ 得出，利用 $\int\Theta^2=575$。二者迫使 $c\in(2/5)\mathbb Z$。反向用 $8s_\delta-\delta^2=2\Theta/5$。这还给出整格本身
$$
 \mathcal H=\mathrm{Sym}^2N+\mathbb Z\cdot 2\Theta/5,\qquad
 \lambda_0=\gcd(10,(N,N)).
$$

## 二　无根基方向的秩检验

写 $B=d/h$，可见时 $d=b$，隐藏时先令 $b\equiv\delta\bmod2L$，取 $d=b/2$。于是 $d\in L^\vee$ 且 $\gcd(h,(d,T))=1$。对可行类 $x$ 的秩 $r$，一次条件给 $m\mid r$。由 $d$ 的两种取法，$c_1=rB+D,\ D\in N$。记 $a=r/h^2,\ H=D/h$。二阶扭曲展开给
$$
\gamma=\operatorname{ch}_2=a d^2/2+dH+A,\qquad
\mu=aQ(d)+(d,H)+\lambda(A).
$$
尚未假设 $a$ 整。与 $tz$ 配对，$t\in T,\ z\in L$，得 $(d,t)(ad+H)+\mu t\in L^\vee$。先在 $T\cap d^\perp$ 上取本原 $t$ 使其配对生成单位理想，因这一饱和子格秩至少二。得 $\mu$ 整。又 $a\in h^{-1}\mathbb Z$，故 $ad+H\in L^\vee$。限制到 $T$ 并用 $\gcd(h,(d,T))=1$ 即知 $a$ 整。这独立核验主卷借线丛检验所取的下界。于是 $H\in L^\vee\cap N_\mathbb Q=N$。

可见时，在偶周期以 $y_\delta(t)$ 测 $\gamma-c_1^2/2$，$(b,t)$ 奇即迫 $a$ 偶。四次整性恰给 $A=m^2H^2/2+K,\ K\in\mathcal H$。沿 [02 第三、四节](./02-index.md) 的六次指标和首项提升，因 $a(1-m)$ 偶，唯一同余式为
$$
 aQ(b)+(b,H)+\lambda(K)\equiv0\bmod m.
$$
二处已由 $a$ 的奇偶处理，五处恰为 (1)。

隐藏时 $ah$ 偶。令 $q=1-ah^2$。代入
$$
 A=D^2/2-qH^2/2+aq\Theta/20+K
$$
恰得 $c_1^2/2-\gamma=-aqs_b+q y_b(H)-K$，因此 $K\in\mathcal H$ 是四次环节的充要条件。六次条件由同一指标公式给
$$
aP+(d,H)-Q(H)+\lambda(K)+x-5x^2\equiv0\bmod h,
\quad P=Q(d)+5/4,\quad x=ah/2.
$$
核对时须先保留 $x-5x^2$。这项总偶，在 $5\mid h$ 时又被五整除，故属于 $\lambda_0\mathbb Z+h\mathbb Z$。$H\mapsto(d,H)-Q(H)$ 模 $\lambda_0$ 可加。二端给 04 的输入，五端当 $5\mid\lambda_0$ 时 $Q(H)\equiv0,\ P\equiv Q(b)/4\bmod5$，所以与 (1) 一致。

## 三　逆构造中最容易遗漏的余数

含根基方向时，02 式 (9) 在 $4\mid m$ 时多出的 $a m/2$ 会影响固定 $n,K$，因 $\gcd(m,\lambda_0)\mid m/2$，可重选时才被吸收。隐藏分支的 $x-5x^2$ 作用类似。这两项分别来自不同位置，不能在求和之前删除。各分支均可先选 $K$ 和一陈余元，再用 02 的逐层整提升。
