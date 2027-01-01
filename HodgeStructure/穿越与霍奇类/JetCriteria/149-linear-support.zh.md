# 固定一张任意维的四次覆盖，余维增加迫使真支撑的余维线性增加

取[第 148 份](./148-cost-per-slot.zh.md)的 $Y,A,P$。给定 $X$，只要求 $H^\bullet(X)$ 同 $H^1(A)\oplus H^1(P)$ 的联合 Hodge 群为直积，可由[第 146 份](./146-uniform-table.zh.md)事后从固定表中选出一行。对同一张 $Y$ 取任意多份拷贝，设
$$
       \alpha\in H^a(X)\otimes\bigotimes_{i=1}^r H^{b_i}(Y)
$$
是有理霍奇类，$a+\sum b_i=2p$，$0\le b_i\le2n$。置 $s=\#\{i:b_i>0\}$，$B=\sum b_i/2$，允许半整数。则
$$
       \boxed{\quad
       \alpha\in N^{\lceil\max(s,B)/(n-1)\rceil}
                   H^{2p}(X\times Y^r,\mathbb Q).\quad}               \tag{1}
$$
尤其当 $X$ 为点，对所有 $r,p$ 同时有
$$
   \operatorname{Hdg}^p(Y^r)\ \subseteq\
                    N^{\lceil p/(n-1)\rceil}H^{2p}(Y^r,\mathbb Q).
$$
这里 $n\ge3$，$\dim Y=n$ 固定。任意维时 (1) 适用于每个光滑射影模型，包括另作任意中心的吹起。没有事先要求这些中心满足霍奇猜想。

## 1. 单项可以从哪几类结构来

令 $\ell_i=\min(b_i,2n-b_i)$，$h_i=(b_i-\ell_i)/2$，$h=\sum h_i$。由硬 Lefschetz，每项从 $\ell_i$ 次乘 $h_i$ 份丰沛类给出。这个乘法会给结果的真支撑增加 $h_i$，可在对应的交中移动一般超平面直接看。不需要逆算子代数。

对 $0<\ell\le n$，由[第 140 份](./140-elliptic-three.zh.md)的泛点公式，有 Hodge 满射
$$
   H^\ell(A)\oplus
   \begin{cases}
     H^n(P),&\ell=n,\\
     0,&\ell\ne n
   \end{cases}
        \oplus N^1H^\ell(Y)\longrightarrow H^\ell(Y).
$$
前两项对应实际代数对应在上同调上的作用，最后一项为包含。第一类与第二类均可从 $\ell$ 个对应的一次位置经杯乘给出。最后一项以下简称余项，只有 $\ell\ge2$ 才可能非零，霍奇级数至多 $\ell-2$。若 $\ell_i=0$，只用零次，不再另分。

## 2. 全部位置不能各自单算

在上述满射的张量上用半单性取 $\alpha$ 的有理霍奇原像，分开处理每个直和项。记选到余项的指标集为 $I$，其大小为 $t$。设
$$
         d=\sum_{i\in I}(\ell_i-2),\qquad
         u=\sum_{i\notin I}\ell_i .
$$
余项的整个张量霍奇级数至多 $d$。因此第 148 份适用，在其余 $u$ 个一次位置中至少可抽出
$$
        c=\max(0,\lceil(u-d)/2\rceil)
$$
份内部配对。这里正是需要把所有位置放在同一个 Hodge 群里计算的地方。不能略过余项对辛群的可能作用，也不能把 $H^a(X)$ 的所有维数都当成可以吸收这些一次位置的来源。

各余项原来已经有一份真支撑，内部各配对给一份实际除子。先将每个一次位置放在独立阿贝尔簇因子上，再经代数对应推回并乘丰沛类，得此项至少在
$$
           N^{h+t+c}.
$$
若保留整个 $(\ell_i)$ 清单，逐项下界取最小值还会比 (1) 更强。

## 3. 数值消去

有 $u\le2c+d$ 及 $d\le(n-2)t$。逐项得
$$
 \begin{aligned}
 B&=h+(u+d+2t)/2\le h+c+d+t\le(n-1)(h+t+c),\\
 s&\le h+t+u\le h+(n-1)t+2c\le(n-1)(h+t+c).
 \end{aligned}
$$
第二行使用 $n\ge3$，且每个正次数但 $\ell_i=0$ 的项已在 $h$ 中计过。因为 $B,s$ 与直和选择无关，所有原像相加仍有 (1)。取 $X$ 为点时 $B=p$，对各个 Künneth 位置相加即得第二个结论。

该估计未证明最优。在 $n=3$ 的指定模型，[第 145 份](./145-threefold-powers.zh.md)已给出所有幂上更强的 $N^p$。$n\ge4$ 时本页在任意幂上给出随余维线性增加的真支撑，距离 $N^p$ 仍有明确差距。
