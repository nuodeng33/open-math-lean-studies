# 同一批局部实分支的固定投影、霍奇方向和强制的次数损失

沿[有限平坦的完全交](./sum-sheets.md)。$\dim Q=\dim S=\dim M=j=2p$，$\epsilon=(-1)^p$，$d=\deg q,\ e=\deg t$。本页取有理系数。设
$$
 F=\operatorname{im}\big(H^j(Q\times S)\longrightarrow H^j(M)\big),
       \qquad G=F^\perp.
$$
因为 $[M]=(NH+kc_1(A))^j$，硬 Lefschetz 给出 $F$ 上交型非退化及环境限制单射。$F\oplus G$ 为霍奇结构直和。

## 一　一个精确的投影

有
$$
         \boxed{\quad \gamma_i=f_i+g_i,\qquad
            f_i=\frac1d\,q^*\eta+\frac1e\,t^*\beta_i,\quad g_i\in G .
                         \quad}                                   \tag{1}
$$
这时还**不要求** $\beta_i$ 有霍奇型。

事实上对所有纯来自 $Q$ 或 $S$ 的 $j$ 次类，(1) 由两份投影公式验证。交叉项为零，一方面 $t_*q^*\eta=0$，另一方面
$q_*t^*\beta_i=0$，由 $[M]$ 的表达式及 $\int_S\beta_i c_1(A)^p=0$ 即可。后一个消失来自 $\beta_i$ 是球面类，在球面上 $H^2=0$。

在每个混合 Künneth 项上，$\gamma_i$ 的配对因球面性质消失。$Q$ 上低于中间次数的类由 $H$ 的幂生成，所以 $q^*\eta$ 项由 $\eta H=0$ 消失。$t^*\beta_i$ 的项按 $[M]$ 展开，每一份贡献需用 $S$ 那一端的正次类乘 $c_1(A)$ 的某一正幂再与 $\beta_i$ 配对，仍为零。这证明 (1)。

于是 $f_i$ 为霍奇类当且仅当 $\beta_i$ 是霍奇类，且此时 $f_i$ 代数当且仅当 $\beta_i$ 代数。前向对 $t$ 推，反向用两投影拉回并用 $\eta$ 已代数。$f_i$ 仅由一份球面的**固定部分**给出。没有断言所用的 $F$ 投影自动有代数对应。

所有 $G$ 中的类都本原，因弱 Lefschetz 保证一切低次类来自环境。整个 $G$ 与 $F$ 的正交性已将给定极化乘 $H^{j-2}(M)$ 消掉。特别在 $G$ 的有理霍奇子空间上，交型乘 $\epsilon$ 正定。

## 二　所有霍奇组合的可行区域

设全部 $\beta_i$ 都是霍奇类，令
$$
        B_{il}=\epsilon\int_S\beta_i\beta_l,\qquad
                         J_{il}=1 .
$$
$B$ 为半正定，因为球面类在 $S$ 上亦本原。由前页与 (1)，
$$
               \epsilon\left(\int_M g_i g_l\right)_{il}
                             = 2I-\frac2d J-\frac1e B .            \tag{2}
$$

特别地，若系数 $c=(c_i)\in\mathbb Q^b$ 使 $\sum c_i\gamma_i$ 是霍奇类，则
$$
           \frac{c^{\!t}B c}e+\frac2d\left(\sum_i c_i\right)^2
                                         \le 2\sum_i c_i^2 .         \tag{3}
$$
取等当且仅当 $\sum c_i g_i=0$。这是因为所设条件迫 $\sum c_i g_i$ 本身为本原霍奇类，故 (2) 在其上严格正定，零向量除外。要同时使整批分支都有霍奇型，就须有 (2) 右边整个矩阵半正定。

若某个有理方向 $\beta\ne0$ 是霍奇球面类，$a=\epsilon\int_S\beta^2>0$，且某一份分支承担 $\beta_i=m\beta$，则该分支本身为霍奇类的必要条件是
$$
                      e\ \ge\ \frac{d\,a\,m^2}{2(d-1)} .             \tag{4}
$$
这里 $d>1$。$e=2N^j$ 因而至少二次增长于目标倍数 $m$。此式适用于同类型中任意成功实现该分支的完全交，不依赖前面的逼近算法。

下一页将给出同样的 $S$ 和固定的 $k$，对所有 $m$ 以 $e=O(m)$ 实现所要求的 $\beta_i=m\beta$，还将证明这一量级不可再降。因此当倍数增长时，容许分支带有非霍奇余量，与要求分支本身已经霍奇，有一个真实的量级差。上述下界没有证明后者可达。
