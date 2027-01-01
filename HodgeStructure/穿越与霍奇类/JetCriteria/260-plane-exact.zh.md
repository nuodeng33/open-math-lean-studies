# 平面幂尖点每一格首次可见的准确层，原链证明

接[257](./257-plane-weights.zh.md)–[259](./259-plane-lower.zh.md)。以下的准确式由独立复核分支先给出。这里补一个在普通 Hochschild 原链上完成的证明，无须比较导出外幂和幂理想的商。沿用 $2\le a<b$、$(a,b)=1$ 及 $j\ge1$ 等约定。放 $h=r+u+2$，则
$$
  \boxed{\displaystyle
        \ell_{jru}=
        \max\left(h,\left\lceil\frac{(j-1)a+h}{j}\right\rceil\right).}
                                                                    \tag{1}
$$
也就是说，$\ell$ 层检出的充要条件是
$$
                 \ell+(j-1)\min(a,\ell)\ \ge\ (j-1)a+h.             \tag{2}
$$
例如 $a=5,b=7,r=u=0$，$j=1,2,3,4$ 的门槛依次为 $2,4,4,5$。而只要 $r+u+2\ge a$，便从一开始固定在 $h$。公式同时适用于局部化和完成。

## 1. 不可见的各层

当 $\ell\le h-1$ 时已由 [259](./259-plane-lower.zh.md) 证明。设 $\ell\ge h$ 而 (2) 仍失败，则 $\ell<a$。在 $C_\ell$ 中 $x^\ell=y^\ell=0$。直接在 [258](./258-plane-upper.zh.md) 的和式中截去为零的槽，可见
$$
             R(y,a)= y^{a-\ell}R(y,\ell),\qquad
             R(x,b)= x^{b-\ell}R(x,\ell).
$$
令 $T_x=R(x,\ell),\ T_y=R(y,\ell)$，原高位链展开为以下各链的线性组合
$$
  P=x^R y^U [x][y] T_x^i T_y^k,\quad
   i+k=j-1,\quad R=r+i(b-\ell),\quad U=u+k(a-\ell).
$$
注意这里 $R$ 单独出现时指非负整数。由 (2) 失败，
$$
                R+U\ge r+u+(j-1)(a-\ell)\ge \ell-1 .
$$
超过末端的各项已直接为零。余下记 $M=x^R y^U$，$g=xM$ 及 $G=\rho(g)$。由于 $g$ 与 $x^\ell$ 都在该层为零，按 259 式 (1) 从 $x^{\ell-1}g=Mx^\ell$ 得
$$
                     x^{\ell-1}G\equiv M T_x
                           \pmod{\operatorname{im}\partial}.
$$
对 $G[y]T_x^i T_y^k$ 取边界。若 $i=0$ 得 $(R+1)P$。若 $i>0$，$[y]\partial T_y=0$ 且 $[y]\partial T_x=-\ell x^{\ell-1}[x][y]$，故边界为
$$
      (R+1)P+i\ell x^{\ell-1}G[x][y]T_x^{i-1}T_y^k
                    \equiv (R+1+i\ell)P.
$$
这里乘在同余式后的因子 $[x][y]T_x^{i-1}T_y^k$ 本身是循环。系数严格为正，故 $P$ 是边界。原高位消失，低位同样由 259 的自然 Euler 收缩消失。

## 2. 一个不要求平坦变形的余圈

设 (2) 成立，故 $\ell\ge h\ge2$。取
$$
 S=k[x,y],\quad I=(x^b,y^a,(x,y)^\ell),\quad D=S/I .
$$
取商映射 $C_\ell\to D$。选择线性截面 $\sigma:D\to S$，将未被杀掉的标准单项式按原样提升。定义
$$
        Q(f,g)=\sigma(f)\sigma(g)-\sigma(fg)\bmod I^2
                 \ \in I/I^2 .
$$
它是对称、归一化的 Hochschild 二余圈，余圈式直接来自 $S/I^2$ 中的结合律。这里剩余项的系数模是 $I/I^2$，无须把 $y^a$ 单独变形成一个自由参数。

在 $D$ 的链上定义读数
$$
 \Phi(c_0[c_1|\cdots|c_{2j}])=
          c_0\, dc_1\wedge dc_2
                         \prod_{i=2}^j Q(c_{2i-1},c_{2i}).
$$
形式微分先取在 $D/k$ 中，再以自然乘法放入
$$
        U=
        \frac{I^{j-1}\Omega^2_{S/k}}
             {I^j\Omega^2_{S/k}+
                    I^{j-1} dI\wedge\Omega^1_{S/k}} .
$$
确实系数和微分的不同提升只改变所列分母中的元素。该映射为两份导子余圈、$j-1$ 份二余圈的杯积再乘首系数，系数模为对称双模，故消去全部边界。

洗牌消项与 258 第三节相同。若某份 $Q$ 中相邻两槽分属不同块，交换首对这样的槽，给异号而等值的配对。余项中头二槽来自 $[x][y]$，二者给 $2\,dx\wedge dy$。每个 $R(y,a)$ 整块给 $y^a\bmod I^2$。因为 $s=\min(a,\ell)$ 时，仅 $i=s-1$ 可有贡献，给 $y^{a-s}\cdot y^s$，包含这个结果已属于 $I^2$ 的情形。$R(x,b)$ 同理。故
$$
       \Phi(P_{jru})=2(j-1)!\ x^r y^u(y^a-x^b)^{j-1}\,dx\wedge dy .
$$

## 3. 此读数一定非零

抽取 $x^r y^{u+(j-1)a}$ 的系数。分母由单项式生成，来自 $I^j$ 的项和来自 $I^{j-1}dI$ 的项都可按 $j$ 个因子来源排列，后者至多把某个指数降一。

* 若用了一次 $x^b$，则 $x$ 次数至少 $b-1>r$。
* 若只用了 $y^a$，则 $y$ 次数至少 $ja-1>u+(j-1)a$。
* 若用了一次 $(x,y)^\ell$，则总次至少 $\ell+(j-1)\min(a,\ell)-1$。由 (2) 它大于 $r+u+(j-1)a$。

所以这个系数在 $U$ 中良定义，值为 $2(j-1)!$。高位非零，整对都在该层单射。结合第一节即得 (1)。这也说明最末的统一门槛 $a+b-2$ 和最先达到门槛的格子是两个不同的读数。
