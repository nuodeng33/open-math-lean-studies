# 不用积分或渐近误差的 Hilbert 求和界

与[第 45 份](./45-hilbert.zh.md)同记号，令 $r=k+1$，$A=a+r$。以下只假设整值数据满足
$$
 \sum_{i=0}^{J-1}\binom{a-i+r}{r}\ \le H\le\
 e\sum_{i=0}^{\lfloor a/d\rfloor}\binom{a-id+k}{k}
 \quad\text{对 }0\le J\le\min(S,a+1).
$$
几何上右侧是加厚过滤，左侧是取一般超平面旗后零维长度的下界。

## 1　上下两端的离散估计

由 Pascal 公式，
$$
       d\binom{x+k}k+\binom{x+k}{k+1}
                   \le\binom{x+d+k}{k+1}.
$$
取 $x=a-id$，把 $i\ge1$ 的项求和，再添回 $i=0$，得到
$$
 A d H \ \le\ (A+rd)e\binom A r .
$$
最后一步用了 $A\binom{a+k}k=r\binom Ar$。反过来，若 $4ri\le a$，则
$$
 \binom Ar-\binom{A-i}r\le i\binom{a+k}k
                  \le \tfrac14\binom Ar .
$$
故当 $4ri\le a$ 对所有 $i<J$ 成立时，有
$$
                      3AJd\le4(A+rd)e .
$$

## 2　一次截断和唯一性

取 $J=\min\{S,1+\lfloor a/(4r)\rfloor\}$。若 $4(A+rd)\le3AC$ 且
$4rCe<ad$，上式给 $Jd\le Ce$，故 $4rJ<a$，这迫使 $J=S$。因而
$$
  Sd\le Ce,\qquad 4rd\le A\quad\Longrightarrow\quad Sd<2e
$$
其中最后的严格不等式还使用 $e>0$。第 45 份的 $K,C$ 和 $2KC\varepsilon<1/(16r)$ 已保证所需的前两条数值前提，因 $d\le Ka$ 且 $a\ge md/(2K)$。在第 47 份大厚度范围内 $4rd\le A$ 也自动成立。这是 $Sd<2e$ 的另一份独立验证。

若两个不同的横向分量都经过 $Z$，各贡献的次数至少为 $e/d$，与后一个不等式矛盾。同一分量以重数二出现也同样被排除。给分量按一般长度加标号后，这两件事是同一条唯一性。
