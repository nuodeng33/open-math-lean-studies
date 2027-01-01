# 子女成组搬运时，交表再带有颜色。每份端点同时负责费用和下一层还可出现的颜色数

本页是计算引理。两端有同样的 $m\ge10$ 个位置，分别切成单元，左端大小为 $a_i$，右端为 $b_j$。左端第 $i$ 组有实数容量 $r_i\ge1$，右端同样有 $s_j\ge1$。记左端的
$$
         A=\log\left(m!/\prod_i a_i!\right),\qquad
         E=\sum_i a_i \log\min(a_i,r_i),\qquad
         L=\sum_i a_i\log r_i .
$$
右端用 $A',E',L'$。给一份从右到左的双射，每个由组 $j$ 去往组 $i$ 的位置携带一种颜色，在该对组上至多 $\sqrt{r_i s_j}$ 种。预先给各对组定一套编号，可补空颜色。允许在每组内各作任一交错搬运。

## 一　轨道长度的分母

记 $n_{ij\alpha}$ 为各颜色的交表，$c_{ij}=\sum_\alpha n_{ij\alpha}$。左右只按相同方式搬运同一匹配与颜色的稳定子，在左端 $A_m$ 中的指数整除
$$
                  2^{2m}\frac{m!}{\prod_{ij\alpha}n_{ij\alpha}!}.
                                                                    \tag{1}
$$
准确说该稳定子投到左边单射。只需检查各边每组各一枚奇偶条件。若双射奇偶本身未规定也没关系。

可分别给两端各取一枚整数，其积被所有 (1) 整除。左端整数的对数至多 $O(m+A+E)$，且不依赖右端。右端同样处理。

确实对素数幂 $q=\ell^j\le m$，称 $a_i\ge\sqrt{m q r_i}$ 的行为大行，大列同样定义。按 [163](./sum-orbit-cells.md) 的思路，本层进位量至多为
$$
      \left(\sum_{i\ {\rm 大}}\sqrt{r_i}\right)
      \left(\sum_{j\ {\rm 大}}\sqrt{s_j}\right)
           +\frac1q\sum_{i\ {\rm 小}} a_i+\frac1q\sum_{j\ {\rm 小}}b_j .
$$
前项分给左右各自的平方，逐层向上取整即可。用 [148](./sum-orbit-young.md) 的 $\Psi$ 估计，左平方求和为
$$
  \sum_{i,l}\sqrt{r_i r_l}\,\Psi\left(\min\left(
                     \frac{a_i^2}{m r_i},\frac{a_l^2}{m r_l}\right)\right)
                   \ll \sum_{i,l}a_i a_l/m=m .
$$
小行 $i$ 只用 $q>a_i^2/(m r_i)$，故按二进分组其贡献
$$
   \ll a_i\big(1+\min(\log m,\ 2\log(m/a_i)+\log r_i)\big)
   \ll a_i\big(1+\log(m/a_i)+\log\min(a_i,r_i)\big).
$$
求和并用 $\sum_i a_i\log(m/a_i)\le A+m$ 及每层取整共 $O(m)$，即得所述上界。

## 二　整份彩色交表的可能数

经两侧单元内的交错群分别搬运，轨道数至多 $\sqrt{R R'}$，其中可取
$$
                 \log R=L-E+C(A+m)                                 \tag{2}
$$
及右端同式，$C$ 为绝对常数。这里支付过的 $E$ 在容量中逐字扣除，才能在任意深度时合计。

先允许两侧各单元内全对称搬运，最后至多乘 $2^{2m}$。无色的表 $(c_{ij})$ 至多 $\exp A$ 种，因为只须指定右侧每枚位置进入哪一行。固定表后，每份 $c=c_{ij}>0$ 的位置只有颜色多重集重要。置 $D=\sqrt{r_i s_j}$，则这一格的选择数至多
$$
               \binom{c+\lfloor D\rfloor-1}c
                         \le (e(1+D/c))^c .
$$
其对数至多 $c(\log D-\log\min(c,D)+O(1))$。并且
$$
 \log\min(c,D)\ge\tfrac12\log\min(c,r_i)+\tfrac12\log\min(c,s_j)
   \ge\tfrac12\left(\log\min(a_i,r_i)+\log\min(b_j,s_j)
               -\log(a_i/c)-\log(b_j/c)\right).
$$
余项 $\sum_{ij} c_{ij}\log(a_i/c_{ij})\le \sum_j b_j\log(m/b_j)\le A'+m$，由条件熵不超过边际熵，或直接应用对数和不等式。对端同理。合计即为 (2)。
