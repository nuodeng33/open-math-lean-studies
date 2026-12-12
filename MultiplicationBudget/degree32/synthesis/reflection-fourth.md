# 一个不要求四次槽有界的整性方程

**定理。** 对任意特征零平凡常数赋值的有序 B 表示，首一中心化后若目标的 19 次及以上系数和末十二次因子 \(D_*\) 的 5 次及以上系数皆整，则 \(D_{*,3}\) 整。四次槽、全部更低槽及八次因子都不需要有界假设。该结论同时适用于原十次铅笔、倾斜铅笔和反射铅笔。只用到所列槽的代数关系，不要求一般位置。

沿用[两次除法](reflection-finite-d.md)的记号。取 \(T\) 为 \(D_*\) 仅保留 5 次及以上的截断，作
\[
             Y=T^2V+TP+R,\qquad T=M_* V+L.
\]
\(V\) 和 \(P_{11},P_{10},P_9,P_7\) 整，前者只用目标到 24 次，后四个只用到 19 次。写
\[
 V=X^8+AX^6+BX^5+CX^4+\chi X^3+\cdots,\quad
 M_*=X^4+kX^2+lX+M,\quad
 F=L_6,\ G=L_5,\ J=L_3,\quad h=\chi-Al-Bk+2kl.
\]
置 \(D_*=T+\delta,\ \delta=tM_*+n,\ n=uX^3+sX^2+rX+c\)。此时 \(u=D_{*,3}\)。整体平移后的第一次商是
\[
 Q=TV+P-\delta V+q,\qquad q=\operatorname{quo}_{D_*}(R-\delta P+\delta^2 V),\quad\deg q\le4 .
\]
第二次商为 \(V-2t\)，余式为
\[
             P_*=Q-D_*(V-2t)=P-2nV+2tL+2t\delta+q .
\]
这是因为最后一个表达式次数至多 11。因而 \(V-2t\) 的 6、5、3 槽仍是 \(A,B,\chi\)，用首一前缀关系知 \(\deg L\le6\)，第二商的常数变化不影响 \(M_*\)。把 \(D_*\) 除以 \(V-2t\) 的余式是 \(L+3tM_*+n\)，故它的 6、5、3 槽为 \(F,G,J+u\)。这些关系也可先用 \(\deg L\le7\) 推出 \(V-2t\)，再由前缀得到 \(L_7=0\)，没有循环依赖。

现在用[补齐两个自由系数的四个高行](reflection-free-rows.md)，其中 \(\alpha\) 是另一个十二次因子减 \(D_*\) 的八次项。真实恒等式为
\[
\begin{split}
 P_{11}-2u&=\alpha h,\\
 P_{10}-2s&=-\alpha F+e_2,\\
 P_9-2(r+Au)&=\alpha(Ah-G)+e_1,\\
 P_7-2(Cu+Bs+Ar)&=\alpha(Ch-J-u-(A-k)G-(B-l)F)+Be_2+Ae_1.
\end{split}
\]
取第七行减去十一、十、九三行的 \(C-A^2,B,A\) 倍，得到
\[
          \alpha(u+J-kG-lF)=(C-A^2)P_{11}+BP_{10}+AP_9-P_7=:N .
\]
再乘 \(h\)，得
\[
        (u-P_{11}/2)(u+J-kG-lF)+h N/2=0.
\]
这是整系数首一式，故 \(u\) 整。全程不除 \(h\) 或 \(\alpha\)。右边新增的两列在上述组合中精确消失。原一、二次位移仍然自由，不能从 \(\alpha\) 整推出它们整。

[完整推导和反例](reflection-free-rows.md) · [补齐自由系数的 Lean 消元](ReflectionFreeRows.lean)
