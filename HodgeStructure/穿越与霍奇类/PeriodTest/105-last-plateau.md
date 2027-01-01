# 点集 Hilbert 函数的末次相等给出一个精确属估计

本页是后面几何提升的数值核心。它只用到 [Macaulay 低值下不再增长，见 Migliore 第 4 节](https://arxiv.org/pdf/math/0502145#page=15)。不需要把全部一阶差分预设为单峰或对称。

设 $a_i$ 为有限支撑的非负整数列，$a_0=1$，满足
$$
          a_i\le i\quad\Longrightarrow\quad a_{i+1}\le a_i .
$$
置 $\delta=\sum_{i\ge0}a_i,\ M=\sum_{i\ge0}i\,a_i$。以下为手证。

**命题。** 若 $M>\delta^{3/2}$，则存在 $k\ge s\ge1$ 使 $a_k=a_{k+1}=s$。取最后一次这样的相等，有
$$
          \boxed{\quad s<\sqrt\delta,\qquad
                    2s M\le\delta^2+s(s-2)\delta .\quad}             \tag{1}
$$
对一般超平面截点的 $a_i=\Delta h(i)$，有 $p_a\le M-\delta+1$。所以 (1) 的后半正给出次数 $s$ 的曲面所对应的属上界，即使还未先造出该曲面。

## 1　将开头和末尾分开

若有末次相等，令 $r=k+1$，$s=a_r$。则
$$
  a_i\ge\min(i+1,s)\quad (0\le i\le r),\qquad
          s>a_{r+1}>a_{r+2}>\cdots>0
$$
末段只列正项。首段若在某个位置低于该界，就从那里开始不增，不能再到 $s$。末段由末次相等和不增得到。

若没有这样的相等，令 $m$ 最小满足 $a_m\le m$。有 $m\ge1$，$a_i\ge i+1$ 对 $i<m$，而从 $a_m$ 开始正项严格下降。这时先使用 $r=m-1$，末段首项容许等于 $m$。

对任一严格下降的正整数尾部 $b_1>\cdots>b_z>0$，记 $c=\sum b_j$，$T=\sum j b_j$。有
$$
                  T\le\frac{\sqrt2}3 c^{3/2}+\frac7{12}c .           \tag{2}
$$
从各项减掉 $z+1-j$，余下是非负不增列，故它的重心不超过 $(z+1)/2$，可将两侧对称位置配对验证。加回去得
$$
             T\le\frac{z+1}2c-\frac{z^3-z}{12}.
$$
用 $z\le c$ 及 $zc/2-z^3/12\le\sqrt2\,c^{3/2}/3$ 即得 (2)，后一式的差乘十二为 $(z-\sqrt{2c})^2(z+2\sqrt{2c})$。

## 2　排除没有相等和相等值过大

先假设没有相等。则 $c\le\delta-m(m+1)/2$。以前段的最低值计算相对 $r=m-1$ 的亏损，由 (2)
$$
 \begin{aligned}
 M&\le (m-1)\delta-\frac{m(m+1)(m-1)}6+T\\
  &\le m\delta-\frac{m^3}6+
                      \frac{\sqrt2}3(\delta-m^2/2)^{3/2}.
 \end{aligned}
$$
第二行舍掉的修正项至多 $-\delta+m/6+7c/12\le0$。置 $x=m/\sqrt\delta\in[0,\sqrt2]$。除以 $\delta^{3/2}$ 的右端为
$$
 f(x)=x-\frac{x^3}6+\frac{\sqrt2}3(1-x^2/2)^{3/2}\le1.
$$
令 $y=\sqrt{1-x^2/2}$，导数为 $y(y-x/\sqrt2)$，故最大值在 $x=1$，与假设相反。

再假设已有末次相等但 $s\ge\sqrt\delta$。对 $r=k+1$，前段的最小总数和最小相对亏损为
$$
 \begin{split}
 \sum_{i=0}^r\min(i+1,s)&=s(r+1)-s(s-1)/2,\\
 B=\sum_{i=0}^r(r-i)\min(i+1,s)
     &=sr(r-s+2)/2+s(s-1)(s-2)/6 .
 \end{split}
$$
因而 $M\le r\delta-B+T$。置 $x=s/\sqrt\delta,\ u=r/\sqrt\delta$，
$w=1-xu+x^2/2$，则 $c\le\delta w$。用 (2) 得
$$
 \frac{M}{\delta^{3/2}}\le
              u-\frac{xu(u-x)}2-\frac{x^3}6+\frac{\sqrt2}3w^{3/2}.
$$
确实舍掉的修正项至多 $-sr+s^2/2-s/3+7c/12\le0$，因为 $r\ge s$ 且 $c\le s(s-1)/2$。此时 $u\ge x\ge1$，$0\le w\le1-x^2/2\le x^2/2$。右端对 $u$ 的偏导为 $w-x\sqrt{w/2}\le0$，故最大不超过取 $u=x$ 时的 $f(x)\le1$。又与假设相反。得 (1) 的第一条。

## 3　尾部用列长的方差作精确估计

在末次相等后，$b_j=a_{r+j}$ 严格下降至零，$b_1\le s-1$。置
$$
        t_l=\#\{j:b_j\ge l\}\quad(1\le l\le s).
$$
因每个正高度最多出现一次，$|t_l-t_h|\le|l-h|$。逐列求和得
$$
           c=\sum_l t_l,\qquad 2T=c+\sum_l t_l^2 .
$$
因此
$$
   s\sum_l t_l^2-c^2
            =\sum_{l<h}(t_l-t_h)^2
            \le\sum_{l<h}(l-h)^2=\frac{s^2(s^2-1)}{12}.
$$
令
$$
       T_*=\frac c2+\frac{c^2}{2s}+\frac{s(s^2-1)}{24},\qquad
       e=\delta-s(r+1)+s(s-1)/2-c\ge0 .
$$
这给 $T\le T_*$。直接展开
$$
   2s(r\delta-B+T_*)-\delta^2-s(s-2)\delta=-e(e+s+2c).
$$
右侧非正，而 $M\le r\delta-B+T$，证明完成。

对正整数 $s<t$，取 $a$ 为 $(1+z+\cdots+z^{s-1})(1+z+\cdots+z^{t-1})$ 的系数。此时末段正好逐级下降一次且前段无超额，故后半不等式取等。若还要求假设及 $k\ge s$，可令 $t$ 充分大。没有宣称前半的 $\delta^{3/2}$ 在所有有限取值上最优。
