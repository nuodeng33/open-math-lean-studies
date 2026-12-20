# 两旗有界时第三旗不可能逃逸

**定理（实）。** 目标 Y 与两旗 \(A,B\) 在有界集中，且
\(Y_{29}\) 和 \(H=S_{14}S_{13}-4S_{11}/3\) 的模有正下界。
在 [B-EIGHT](B-EIGHT.md) 的八式外同时要求剩余两商式，
即 [B-FIFTEEN](B-FIFTEEN.md) 的 \(r_*\parallel s_*\)，\(h\ne0\)。
那么 \(\theta\) 一致有界。允许 h、p、q 逼近零，不要求其它标签一般。
本页及 [单轴页](B-THETA-AXES.md)、[三个角](B-THETA-CORNERS.md)、
[最后退化轴](B-THETA-BELL.md) 共同给出证明。

仍用 [B-HZERO](B-HZERO.md) 的 \(X,D\) 剪切和 \(S,E,T\) 平移。
设有反例列，两旗与目标均取极限，\(|\theta|\to\infty\)，
故 \(|\sigma|=|h\alpha|\to\infty,\ |\alpha|\to\infty\)。
以下必要时取子列，所有大小比较指模，\(\gg\) 表比值趋无穷。
置
\[
 R=\max(|u|,|X|,|D|,|\alpha|),\quad W=\max(|w|,|S|,|E|),\quad
 b_0=m+3hu+3\sigma/2 .
\]
\(\theta=O(R)\)。沿用 B-HZERO (1) 的精确式，
特别是 \(b_0,g_0\) 有界，
\[
 \begin{split}
 m&=b_0-3hu-3\sigma/2,\quad C_z=-s_*=-(m,3y,3x),\\
 G_w&=3hu^2-2b_0u-6xy+g_0=\alpha(m+\sigma),\\
 2xy&=h(u^2+\alpha u+\alpha^2/6)+O(1+|u|+|\alpha|),\\
 (r_*)_w&=2s_*,\quad r_*=\varphi_z/T+\alpha L\quad(T\ne0).              \tag{1}
 \end{split}
\]
在比例中可用 \(r^0=r_*-2ws_*\)。当 \(\alpha=o(R)\)，
\(W=O(R^2)\)，商的三次部仍用 [B-AXES §1](B-AXES.md)。
因为原商及平移中新增的 \(\theta\) 权为一，且 \(\theta=o(R)\)。
权七的正规势除 \(-\sigma T^2/2\) 外随 \(\theta\) 的修正只在 J，
为 \(\theta(-3u^6+7u^4w-3u^2w^2-w^3)\)。
势的三次项 \(CS^2\) 可有权六，以下估计仍保留。
支撑复核见 [脚本](b_theta_weights.py)。

## 1　排除 \(W\gg R^2\)：w 主导

若横向量 S,E 至少一个与 W 同阶，则另一变量的偏导及 T 行给
\(T=O(RW),\, SE=o(W^2)\)，如 B-HZERO §2。
若 w 此时也与 W 同阶，z 三行除 \(w^3\) 后，
按剪切方向分别得 \(h,q-3E/w,p-3S/w\to0\)；
其中 \(P_w,Q_w\) 所来自的 \(w^2\) 项只在 D,X 方向有线性首项。
这迫 \(h,pq\) 同时趋零，与 H 离零冲突。

先处理 w 单独主导。由 \(z\) 行，
\(\varphi_z/w^3=(h,q,p)+o(1)\)，
至少一分量离零，而 \(G_z=O(R|w|)\)，故
\[
       |T|\gtrsim |w|^2/R,\quad \rho=w^2/T=O(R),\quad S,E=O(R^2).
\]
最后一式用两横向行吸收 \(o(|T|)\) 的一次系数。
由 T 行 \(2SE+G=\sigma T\) 得 \(\sigma=O(R^3/|w|)=o(R)\)。
z 行除 \(Tw\) 后给
\[
          6hu-2b_0+h\rho=o(R),\quad 6x=p\rho+o(R),\
          6y=q\rho+o(R).                                               \tag{2}
\]
若 h 离零，\(\alpha=o(R)\)，即 (2) 给方向 \((1,-p,-q)\)，
且 \(|u|\asymp R\)。第一商式迫 \(h-2pq\to0\)。
因按比例可直接用 \(r^0\)，(1) 和 B-AXES §1 仍迫该方向
\(M_4=0\)，与 \(2M_4(1,-p,-q)=-5pq\ne0\) 冲突。

若 \(h\to0\)，\(pq\) 离零，(1)–(2) 给 \(\rho,x,y=o(R)\)。
若 \(u=o(R)\)，则 \(|\alpha|=R\)，两横向行改给 \(S,E=o(R^2)\)。
因 \(\theta=o(R)\)，\(r^0/\alpha^3\to (2pq,q,p)\)。
平行性给 \(x,y=O(|m|)=O(|\sigma|)\)，
而 \(G_w=\alpha(m+\sigma)\sim-\alpha\sigma/2\) 与 (1) 的多项式表达矛盾。

故 \(|u|\asymp R\)。[B-HZERO §3.2](B-HZERO.md) 的 (5) 仍逐项成立。
确实 \(\theta=o(R)\)，G 的四次部未变，J 的 \(w^2\) 系数
新增 \(-3u^2\theta=o(R^3)\)，\(w^3\) 系数仍用精确 j。
令 \(\omega=u^3/w\)。该节由 (5) 算得 \(\sigma=o(|\omega|)\)，
\(\rho=O(|\omega|)\) 时与比例条件矛盾。
若 \(|\rho|\gg|\omega|\)，则 \(\alpha\sim\rho^2/(5\omega)\)
及 \(b_0\sim-5pq\omega\)，与 \(b_0\) 有界、\(\sigma\) 无界矛盾。
这里没有使用该文随后对 \(g_0\) 的一般性。

## 2　一个横向量主导，且其纯三次系数离零

记大、小横向量为 \(D_1,D_2\)，对应一次系数为 \(P_1,P_2\)。
首个情形为 S 主导且 \(\ell\) 离零，或 E 主导。
由 [B-GROWTH §2](B-GROWTH.md) 至 (7) 的部分，取
\(U=\max(1,|u|,\sqrt{|w|})\) 有
\[
 R^{3/4}\ll U\asymp|u|=O(R),\quad W=O(\sqrt R\,U^2),\
 T=O(W+RU^4/W),\quad D_2=O(R^2U^2/W).
\]
且 \(f=7u^4-6u^2w-3w^2=o(U^4)\)，对应的原 d 或 v 是 \(O(U)\)，
分别记作 i。若与 i 匹配的 \(b=q\) 或 p 离零，
该文的 Euler 矛盾已足够。只需处理 \(b\to0\)，此时 h 离零。
以下给出加强版：
\[
        W=O(U^{5/2}),\quad (P_1)_w=o(U^4/R),\qquad
                     (P_1)_u=o(U^5/R).                                \tag{3}
\]
取偏导沿原 v,d 固定的方向。
因 \(i=O(U)\)，该文 (5) 及支撑表给 \(P_1=O(U^5)\)：
其中 \(R^2U^2=o(U^5)\)，双权 \((1,3)\) 项还含 i。
由大变量偏导减 \(D_2/D_1\) 倍小变量偏导，
\(W^2=O(U^5+R^3 U^6/W^2)=O(U^5)\)，因 \(R^3 U/W^2=o(1)\)。
于是 \(U\gg R^{4/5}\)。

重用该文 (7) 的误差表。J 两个导数的界改成
\(O(R^4+U^4R)\)、\(O(UR^4+U^5R)\)，
因 \(J_{52}\) 含 \(dv=O(UR)\)。
其余三列不变。逐行除 \(WU^4/R,WU^5/R\) 后均趋零，
例如 \(R^2 W/U^5=O(R^2/U^{5/2})=o(1)\)，
\(R^4/(W U^2)=o(1)\)。这给 (3)。
再去掉 \(if+(P_1)_{50}\) 外各项，导数界为 \(O(R^2),O(R^3+UR^2)\)，
也全是相应小量。由 \(u\partial_u+2w\partial_w\)
得 \((P_1)_{50}=o(U^6/R)\)。
所以 \(b=o(U/R)\)，再由 w 行 \(f_w\asymp U^2\)
得对应剪切坐标 \(Y=D\) 或 X 为 \(o(U^2/R)\)。

由 (1)，\(\alpha=O(U)\)，且
\(1+\alpha/u+(\alpha/u)^2/6\to0\)。特别
\(|\alpha|\asymp U,\ |m|\asymp U\)。
另一方面，在 \(r^0\) 中与大横向量相乘的一行
（S 主导时第 6 槽，E 主导时第 5 槽）
为 \(-\alpha D_1+O(RU^2+R^2)\sim-\alpha D_1\)。
而 \(\bar3\) 行为
\[
 O(U^3+R^2+|b|U^2R+|b|UW+U|D_2|)=o(U^2 W/R).
\]
这些支撑见 B-HZERO §1 并保留 \(\theta=O(U)\)，
轴外的二次纯项至多 \(O(R^2)\)。
由平行式，该行乘 \(O(R)\) 的法向分量必须等于上一行乘 m，
后者与 \(U^2W\) 同阶，矛盾。

## 3　第一横向量主导且 \(\ell\to0\)

此处 \(q\) 离零。设 \(|S|\asymp W\gg R^2,\ w,E=o(W)\)。
与 [B-H-ELL §1](B-H-ELL.md) 相同，
\[
 T=O(W+(R^5+R|w|^2)/W),\quad E=O(R^2),\quad
 S C_z+P_z=o(RW+R^4+|w|^2).                                         \tag{4}
\]
这里 \(\sigma=O(R)\)，用 T 行时
\(\sigma T/W=O(R+R^6/W^2+R^2|w/W|^2)=o(R^2)\)，
其它估计只用双权表。若 \(|w|\gg R^2\)，
[B-HZERO (4)](B-HZERO.md) 仍给 \(s_*\) 的方向趋 \((0,0,1)\)。
若 \(|w|=O(R^2)\)，w 行给 \(P_w=o(R^3)\)。

**先有 \(\alpha=o(R)\)。** 否则 \(r^0\) 由 \(-\alpha S(q,0,1)\) 主导，
所以 \(m/(3x)\to q,\ y/x\to0\)。这已排除 \(|w|\gg R^2\)。
若 \(|u|\asymp R\)，因 \(D=o(R)\)，
\(P_w\sim-5qu^3\)，不可能。
若 \(u=o(R)\)，则 \(m\sim-3\sigma/2,\ |x|\asymp|\sigma|\)。
左边 \(xy=o(|\sigma|^2)\)，(1) 却给 \(2xy\sim\sigma\alpha/6\)，矛盾。

若 \(|u|\asymp R,\ |w|=O(R^2)\)，则 \(P_w=o(R^3)\) 先迫 D 与 R 同阶。
P 的五次部 \(D f+q u^3(4u^2-5w)\) 不读 X，
故 X 行给 \(W=o(R^3)\)。于是 \(P_z=o(R^4)\)，连同 w 行，
如 B-H-ELL §2 用 D 偏导及 Euler 得 \(f=o(R^4),\,4u^2-5w=o(R^2)\)，不可能。
若 \(|u|\asymp R,\ |w|\gg R^2\)，由 \(s_*\) 方向，
\(D=o(R)\)，且 \(h\to0\)。若 \(|\alpha S|\gg R^3\)，首、末行比趋 q，矛盾。
否则 \(r^0_1\sim5q u^3,\ r^0_2=O(R^3)\)，仍冲突。
因此 \(u=o(R)\)。

**单轴。** 现在 \(XD=o(R^2)\)，即只余 X 或 D 主导。
设 \(U=\max(1,|u|)\)，第一比例式（\(\bar3\) 行消掉法向最大分量对应的行）给
\[
 |\alpha|W=O(U^2R+R^2),\qquad |\alpha|=o(1+U^2/R),\qquad E=O(R+U^2).
                                                                         \tag{5}
\]
确实 (1) 给 \(XD=O(R+U^2+|\alpha|^2)\)，
\(r^0\) 三次项中，除 \(\alpha S\) 外都在 \(O(U^2R+R^2+|\alpha|R^2)\) 内，
而 \(|m|=o(R)\)，\(q\ne0\)。故可吸收 \(|\alpha|R^2\)。
最后一项用 T 行，
\(G|_{w=0}=O(R^3+U^2R^2)\)，\(G_w=O(|\alpha|U)\)，
\(|\sigma T|/W=O(|\alpha| R)=O(R+U^2)\)。
尤其 \(U\gg\sqrt R\)，且 \(\alpha E=o(U^3+R^2)\)。

以下使用 [B-AXES-ENDS §1](B-AXES-ENDS.md) 的细化估计。
在 X、D 两行中，除 \(S C_z+P_z\) 外的误差（整行已除 S）
为 \(o(R W+U^4+|w|^2)\)。
确实 \(|\theta|=O(U)\)，沿剪切后双权表仍给
\[
\begin{split}
 P_{X,D},Q_{X,D}&=O(R^3+U^4+|w|^2),\\
 J_{X,D}&=O(R^5+R^2(U^4+|w|^2)+|w|^3),\\
 T&=O(W+(R^4+R(U^4+|w|^2))/W).
\end{split}
\]
若 D 主导，须有 \(U^4=O(RW)\)。
否则 D 行先给 \(f=o(U^4+|w|^2)\)，
所以 \(|w|\asymp U^2,\ |u^2+w|\asymp U^2\)。
但 w 行中 \(P_w\sim-6D(u^2+w)\)，其它项为 \(o(WRU^2)\)：
用 \(G_w=O(U^2)\)，\(J_w=O(R^4+U^3R^2)\)，\(E=o(W)\) 及上式即可。
于是 \(U^4=O(RW)\)。D 行再给 \(|w|^2=O(RW)\)，
但 X 行只剩 \(S C_X\sim-3SD\)，因 \(P_X=O(R^3+R|w|)\)，矛盾。

若 X 主导，则 \(D=O(1+U^2/R)\)。
第二比例式 \(r^0_1-(y/x)r^0_2=0\) 给
\(5q u^3-3(B-\ell)X^2=o(U^3+R^2)\)。
这里含 \(\alpha E\) 的项已由 (5) 界定，
\(|\alpha Sy/x|=O((U^2+R)(1+U^2/R))=o(U^3+R^2)\)；
不含 \(\alpha\) 的两项 \(6u^2D,6u^2X\) 消至 \(O(U^2)\)。
故 \(5u^3\sim3X^2\)，\(|\alpha|W=O(R^{7/3})\)，\(W=o(R^{7/3})\)，
X、D 行改进界给 \(w^2\sim-XS\)。
于是 \(R^{3/2}\ll|w|\ll R^{5/3}, D=O(R^{1/3})\)，
\(T=O(W), E=o(R)\)（用 \(G=O(R^3+|\alpha|U|w|)\)）。
w 行中 \(J_w\sim3qXw^2\)，
\(P_w=-5qu^3+3(B-\ell)X^2-6y w+o(R^2)=o(R^2)\)，
\(Q_w=O(R|w|)\)，\(TG_w=o(WR^2)\)，矛盾。
这些次数界允许 \(\theta\) 带 u 的权。至此 \(W=O(R^2)\)。

## 4　只剩一条轴

若 \(|T|\gg R^3\)，则 \(\sigma T=O(R^4)\)，故 \(\sigma=o(R)\)。
z,w 行给 \(G_z=o(R^3),G_w=o(R^2)\)；
S,E 行给 \(S,E=o(R^2)\)。若 \(h\to0\)，如 B-HZERO §4 得 \(u,w=o(R),o(R^2)\)，
其中在推 w 的结论前要保证形状未全部塌缩。
确实若 \(u,X,D=o(R),\ |\alpha|=R\)，则
\(C_z\) 方向由 \(r^0\) 给出，仍是 §1 中 \(m\sim-3\sigma/2,\ x,y=O(|\sigma|)\)
的不可能情形。
若 h 离零且 \(|u|\asymp R\)，\(\alpha=o(R)\)，
由 [B-AXES §3](B-AXES.md) 同样的三次部，逼到
\(\beta=pq/h=2,\ X/u\to-p/2,\ D/u\to-q/2,\ w/u^2\to2/3\)。
此时要改用中心方向：原 w 行中 t 的系数为 \(c\sigma\)，
加 c 倍常数方向后为零，\(c=(\theta-\theta_0)/h=o(R)\)。
剩余项除 \(hu^5\) 后仍为 \(1/3\)，因额外项为 \(O(cR^4)=o(R^5)\)，矛盾。
若 h 离零且 \(u=o(R)\)，由 \(G_X,G_D\) 直接给 \(w=o(R^2)\)。

若 \(T=O(R^3)\)，按原七元权 \((1,1,1,2,2,2,3)\) 取极限。
当 \(\sigma\) 与 R 同阶，h 离零。有 u 或 w 留首阶时，
[B-ANGLE-ROWS](B-ANGLE-ROWS.md)、[B-ANGLE-ZERO](B-ANGLE-ZERO.md)
排除全部普通和降秩角。这里仅用所有 \({\cal Q}=0\) 候选中
最后两商比例至少一个首项非零，不用十行的次项计数。
若两者都不留首阶，(1) 迫 \(X,D\) 同时与 R 同阶，
与 [B-GROWTH §3](B-GROWTH.md) 矛盾。
该节一旦有 \(W=O(R^2)\)，并不使用 \(p,q,\ell\) 离零。

当 \(\sigma=o(R)\) 且 h 离零，B-AXES §3 同样排除 u 留首阶。
若 u 为零而 w 非零，原权七式有 \(XD=0,\ s e=0\)，
其中 s,e 为两原横向量。s,e 两行给 \(2et=3Dw^2,\ 2st=3Xw^2\)，
故 u 行仅余 \(hw^3\ne0\)。若 \(h\to0\)，
B-HZERO §4 对权七势的两个单位理想及 \(u=0,w\ne0\) 的处置仍适用。

以上余下的情形均满足 \(u=o(R),w=o(R^2),\sigma=o(R)\)，且 \(XD=o(R^2)\)。
若 \(h\to0,\ |\alpha|\asymp R\)，还需核对 \(X,D=o(R)\) 不可能。
在此角权七势给 \(S E=o(R^4)\)，若 T 的首项非零，
两横向行迫 \(S,E=o(R^2)\)，立刻同 §1 矛盾。
若 T 也塌缩，换尺度 \(R_0=\max(1,|u|,|X|,|D|,|\theta|)=o(R)\)，
下一节给出 \(\max(|w|,|S|,|E|)=o(R^2)\) 或直接矛盾。

## 5　排除 \(|\alpha|\asymp R\) 的塌缩例外

此时 h 趋零，pq 离零。设 \(u=o(R),w=o(R^2), XD=o(R^2)\)。
若 X 或 D 与 R 同阶，记主轴为 \(X_1\)，另一轴为 \(Y_1=o(R)\)。
与 \(X_1\) 对应的商行消去另一行，按 (3) 的三次式
（[B-HZERO](B-HZERO.md) 中的 (3)，三次亦保留 \(\alpha\)）
给
\[
           E_1\sim b\alpha^2,\qquad S_1=o(R^2),
\]
其中 \((E_1,S_1,b)=(E,S,q)\) 或 \((S,E,p)\)。
第二式用 \(SE=o(R^4)\)；T 若无界于 \(O(R^3)\) 则横向量早已是小量。
写 \(P_1,Q_1\) 为 S₁、E₁ 的一次系数。
令 \(U=\max(\sqrt R,|u|,\sqrt{|w|})=o(R)\)。
S₁ 行给 \(T=O(R^2+U^4/R)\)，因为由双权表
\(P_1,Q_1=O(R^4+RU^4)\)。

在 \(X_1\) 行，\(Q_{1,X_1}=f+O(UR^2+U^2R)\)，
\(C_{X_1}=o(R)\)，\(G_{X_1}=O(R U^2)\)，
\(J_{X_1}=O(U^2R^3+U^5R)\)。
用 \(S_1=o(R^2)\) 除以 \(R^2(U^4+R^3)\)，得 \(f=o(U^4+R^3)\)。
若 \(U\gtrsim R^{3/4}\)，则 \(f_w\asymp U^2\)，
w 行的 \(E_1X_1 f_w\) 与 \(R^3U^2\) 同阶。
\(Q_{1,w}-X_1 f_w=O(U^3+R^2)\)，
\(P_{1,w}=O(RU^2)\)，\(J_w=O(R^4+U^3R^2)\)，\(G_w=O(R^2)\)，
故其余全为小量，矛盾。
于是 \(U=o(R^{3/4})\)，此时 \(T=O(R^2)\)，
\(P_1,Q_1=o(R^4)\)，\(C=o(R^2)\)。
E₁ 行迫 E₁ 纯三次项的系数趋零，只可能 \(E_1=S,\ell\to0\)。
但 \(Y_1\) 行中 \(C_{Y_1}S^2\) 与 \(R^5\) 同阶，
而 \(P_{1,Y_1},Q_{1,Y_1}=o(R^3)\)，\(J_{Y_1}=o(R^5)\)，
\(G_{Y_1}=O(R U^2)\)，矛盾。
以上所有双权估计中 \(\theta=O(R)\) 只计入第二组。

最后设 \(X,D=o(R)\)。若 \(S,E=o(R^2)\)，
由 \(r^0/\alpha^3\to(2pq,q,p)\) 照 §1 即矛盾。
否则一项与 \(R^2\) 同阶，另一项是小量。
因 \(m\sim-3\sigma/2\)，\(xy\sim\alpha\sigma/12\)，
有 \(\max(|x|,|y|)\gg |m|\)。从 (3) 可知
\(r^0_0=o(R^3)\)。当 S 大时这迫 \(S/\alpha^2\to 2p\)，
且 \((r^0_1,r^0_2)/\alpha^3\to(q,-p)\)，
当 E 大时同理得 \((-q,p)\)。于是
\[
                   |x|\asymp|y|\asymp\sqrt{R|\sigma|}.
\]
重置 \(R_0=\max(1,|u|,|X|,|D|,|\theta|)=o(R)\)，
则 \(W\gg R_0^2,\ w=o(W)\)。用 B-GROWTH §2 至 (7) 后的原矛盾，
只可能 \(\ell\to0,\ S\) 主导。若 \(|w|\gg R_0^2\)，
(4) 的细化 [B-HZERO (4)](B-HZERO.md) 迫 \(y=o(x)\)，不可能。
若 \(w=O(R_0^2)\)，则 \(P_w=o(R_0^3)\)，
与 §3 一样先排 \(|u|\asymp R_0\)。
现在 \(|X|,|D|\asymp R_0\)，重用 §3 的 D 主导论证：
该段只用 \(|D|\asymp R_0,\ \theta=O(R_0)\) 和势的支撑，
不要求 X 为小量。具体在 \(U^4\gg R_0 W\) 时，
\(S C_D=O(WR_0)\) 仍是小量，D 行、w 行给同一矛盾
（此处可用 \(G_w=O(R_0^2)\)）；否则仍由 X 行的
\(S C_X\) 独占首项排除。

因此最终 **\(\alpha=o(R)\)**。剩下
\[
 |X|=R\ \text{或}\ |D|=R,\qquad u,\alpha=o(R),\
 w=o(R^2),\quad S,E=O(R^2).
\]
另一剪切坐标为 \(O(1+(|u|^2+|\alpha|^2)/R)\)。
这正是 [单轴页](B-THETA-AXES.md) 的入口，该页给出最后矛盾。

全部结论是经典证明。运行 `python -B b_theta_weights.py` 核对所用主项，
另见 [脚本输出](b-theta-replay.txt)。
