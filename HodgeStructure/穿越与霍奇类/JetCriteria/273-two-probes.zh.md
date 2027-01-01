# 十九与三。以两个整数点积证明外层不可能

沿 [270](./270-second-carrier.zh.md) 的有理折算 $P$ 和十九个线性读数 $J=(H,D,C)$，以 [272](./272-three-letter-compression.zh.md) 的五十九个第一块为输入。这里给出与原脚本不同的证明，有限部分见 [QuestScore](./QuestProof/QuestScore.lean) 至 [QuestReject](./QuestProof/QuestReject.lean)。

## 一　先筛到七行

把一个自然数 $f$ 的第 $j$ 组十四位解成
$$
    f_j=\left\lfloor f/2^{14j}\right\rfloor\bmod16384-4096,
             \qquad 0\le j<19 .
$$
前九份为 $H$ 系数，后九份为 $D$ 系数，末份为 $C$ 系数。Lean 中的 J f t 表示 $f\cdot J(t)$。注意小层分子 $t$ 不必先取模 $114$，计算只用 $16t\bmod19,2t\bmod3,t\bmod2$。当 $19\nmid t$ 时 $C=0$，因 $\chi(19)=1$。当 $19\mid t$ 时仅 $C$ 可非零。其余正负号按 270 第二节的表。

对第一块 $A$，令 $T=(1,\ldots,1,0,\ldots,0)$ 前九项为一。定义
$$
      b_A(f)=f\cdot T-\sum_{t\in A} f\cdot J(t).
$$
这就是 debit，四个可变分子按低位在前的七位分组装在一个自然数中，首项 $6$ 另扣。Quest.codeScore 将无编码形式与编码形式相接。

由 Quest.unitBound、tariff、separator 和 testHigh，对每个 $A$，在三十四行形式中至少有一份 $f$ 满足
$$
 \max_{0\le x<114}|f\cdot J(x)|\le4096,\qquad b_A(f)\ge16384.
$$
若后一处取等，还能使 $(f,b_A(g))$ 是 tickets 七个记录之一，$g$ 为固定的 probe。后一列不给求和结果另加假设。它由 $A$ 自动确定，内核直接核对。

与 270 相同，第二块必为五字。若有外层字母，必有至少两枚。乘共同分母后 Quest.saturate 的整数等式迫使三枚小层全取 $4096$，两枚外层全取 $2048$，且 $b_A(f)=16384$。按 270 第一节达到外层上界的必要条件及和零，外层两枚必同在 $114q$ 层，$q=2$ 或 $5$。

## 二　只用另一行判相遇

将第二块按这一层的分子写成 $(qx,qy,qz,a,b)$，其中
$$
 0\le x\le y\le z<114,\qquad 0\le a\le b<114q,\qquad q\nmid a,b .
$$
末项表示两者都不被 $q$ 整除。对任意编码 $h$，scaled 是
$$
 L_{q,h}(v)=
 \begin{cases}
     2h\cdot J(v) &q=2,\\
     h\cdot(J(v)-J(23v)) &q=5.
 \end{cases}
$$
它是 $4h\cdot J(P[v/(114q)])$。于是十九坐标总和给
$$
     4\big(b_A(h)-h\cdot(J(x)+J(y)+J(z))\big)
             =L_{q,h}(a)+L_{q,h}(b).                                 \tag{1}
$$

Quest.boundRows 对每份记录把小层 $114$ 位与两档外层直接扫一遍，确保所有达到所需上界的位置都包含在各自列表中。外层要测的值为 $8192$，因为已经乘四。现在只需检验这些列表中的有序五元组。Quest.noJoint 给出三种情况至少发生一种。

* $q(x+y+z)+a+b$ 不被 $114q$ 整除。
* $h=g$ 时式 (1) 失效。
* 有一个 $0\le s<114q$ 将五字都乘成非零且余数和为分母的一倍或四倍。

于是所有外层不可能。Quest.exterior 以原始第一块的五个分子、第二块的上述五个分子、年龄与顺序条件、和零及 (1) 为输入，推出第二块存在违反年龄条件的乘数。在此定理中 $h$ 量化到全部自然数，证明只用其中由第一块选出的一行和固定的 $g$。这不要求额外的几何等式，因为 270 第一、二节已给出完整十九坐标等式。关于任意层的投影、折算和分布格边界沿用手证。
