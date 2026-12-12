# 完整四次窗口中第二个奇方向的排偶

**定理。** 对[完整四次窗口](reflection-free-wide.md)剩下的 \(\bar\lambda=0,\bar g\ne0\) 情形，反射固定且剩余作用恒等的位不能有奇剩余次数。结合[第一方向](reflection-free-first.md)，可在 \(I_{\rm first}\) 中模二删去整个四次单独发散区。两个低位移始终独立。

以下所有阶都取自第一次反射铅笔的位。反设剩余次数奇。整常数域上 \(-59\) 不是平方，任一有理不可约偶次多项式在纯超越的标签域上仍不可约，故这样的根不在剩余域。

## 1. 统一展开

改取 \(\omega=G\)，即 \(g=1\)。在上文的记号外置
\[
 d=r_0/t,\quad q=c/t^2,\quad w=1/t,\quad X=s/t,\quad v=\omega^2,\qquad
 D_0=V_2-Ck+k^3,\quad L=L_2-kL_4,\quad U_0=P_6-2kP_8 .
\]
本页 \(p=P_{11}/\omega,\ j=(L_3-kG-lF)/\omega,\ M_0=j-p\)。沿用 \(H=h/\omega,\ N=(CP_{11}-P_7)/\omega\)。有 \(p=\alpha H,\ N=\alpha j\)。由七组合及高行 \(p=j\) 和 \(p=-2j\) 在剩余中成立，故 \(p,j\to0\)。\(K,\lambda,H,X,d,q\to0\)。记 \(\delta=\max(|d|,|q|)\)。\(O(a,b)\) 以两者绝对值最大值为界，\(o\) 同理。

将[上文](reflection-free-wide.md)的九、十行依次除以 \(t^2\)。九行首先给 \(2qd/w=1+O(X^2,w)\)，故 \(d,q\) 非零。接着
\[
\begin{aligned}
 w&=2qd(1+O(X^2,w)),\\
 X&=d(F-vd^2+O(X^2,w)),\qquad X=O(d),\\
 p&=2Xd/q+2dN+O(Xd\,p,\ dN(X^2+w),\ wd).
\end{aligned}                                                     \tag{1}
\]
最后一式由第十一行，误差中 \(w^2/q=O(wd)\)。上式 \(O(X^2+w)\) 表示两项各自的界，不假定它们不抵消。

从低三行及第七组合，先有
\[
\begin{aligned}
 K&=3X+2qF+O(w),& \lambda&=3d+2q+O(w),\\
 M_0&=K+\lambda F-2X-2dF+qN+O(w),\\
 H&=4Xd+q(2j-p)-w(D_0-2F/3+o(1)).
\end{aligned}                                                     \tag{2}
\]
后文在 \(F\to0\) 时要精确保留
\[
\begin{aligned}
 K&=3X+2qF+w(L+o(1)),\\
 M_0&=K+\lambda F-2X-2dF+qN+w(-2L/3+o(1)),\\
 H&=4Xd+q(2j-p)-w\{D_0-2F/3-2dL-2qL/3
                          +O(K,j,p,H)+o(\delta)\}.
\end{aligned}                                                     \tag{3}
\]
说明误差的来源。这里 \(X=o(d)\)。六组合的 \(t^2\) 系数趋于 \(-L\)。七组合的 \(t\) 系数除以 \(\omega\) 趋于 \(-2L/3\)，因 \(Y_{21},Y_{17},Y_{15}\) 依次给 \(L_1/\omega\to W_0,\ P_5/\omega\to2L_4/3,\ P_3/\omega\to2L_2/3\)，其中 \(W_0\) 为四次商的常数。第三组合的 \(t^2\) 系数除以 \(\omega\) 在 \(K,H,\lambda,j,p=0\) 时为 \(D_0-2F/3\)，当 \(F=0\) 时没有单独的 \(\lambda\) 一次项。混合项 \(tr_0\) 的系数趋于 \(-2L\)，常数列给 \(-q\mathcal U_3\)，\(\mathcal U_3\to2L/3\)。其余 \(s^2,sr_0,ts\) 及更低项在括号内都是 \(o(\delta)\)。[精确脚本](reflection_free_second.py)中的 low 核验这些系数。

### 高行

由 \(24H-15K\lambda\) 的恒等式，\(\tau/\omega=O(H,K\lambda)\)。记 \(\mathcal E=O(H,K\lambda)\)。先按 \(Y_{25},Y_{23},Y_{21},Y_{19}\) 作三角回读，有
\[
 \begin{aligned}
 p+2j &=\lambda(3D_0/4+F/2+5v\lambda^2/256)+\mathcal E,\\
 N &=-2F/3+\lambda L/4+
             O(\lambda F,\lambda D_0,v\lambda^2,H,K\lambda).
 \end{aligned}                                                    \tag{4}
\]
在这些式子中可将 \(B/\omega,l/\omega,\chi/\omega\) 换成 \(\lambda/4,-3\lambda/8,k\lambda/4\)，误差属 \(\mathcal E\)。将 \(A=2k+K\) 换为 \(2k\) 也只引入此误差，因为当这三个奇系数均为零时，不论 \(A\) 如何，\(p+2j=0,N=-2F/3\) 在目标奇部为零时精确成立。程序 high 从 \(T^2V+TP\) 生成各槽，并在第二式中以第一式消去 \(p\)。这里保留了奇量三次项 \(5v\lambda^3/256\)。

### 商侧两行

对商侧六行减 \(F\) 倍第五行，第三组合减 \(M_0\) 倍第五行，消去八次常数。记系数为 \(A_6,B_6,A_3,B_3\)，后三行再减第五行之前，第五行的对应系数为 \(A_5,B_5\)。精确等式为
\[
\begin{aligned}
0={}&\mathcal U_6-F\mathcal U_5-\alpha(A_6+s-Fr_0)
                   -\alpha^2 B_6+\alpha^3(K-\lambda F),\\
0={}&\mathcal U_3-M_0\mathcal U_5
 -\alpha\{A_3-M_0A_5+(K-M_0)r_0+\lambda s\}\\
 &-\alpha^2(B_3-M_0 B_5)+\alpha^3(2K\lambda-H-M_0\lambda).
\end{aligned}                                                      \tag{5}
\]
系数来自[完整自由列](reflection-free-first.md#2-比较三种尺度)的同一个投影，\(A_5\) 整，\(B_5\to-5/3\)。有
\[
\begin{aligned}
 B_6 &=D_0+2F/3+15v\lambda^2/64+O(K,H,F\lambda),\\
 B_3 &=\lambda(D_0-F+15v\lambda^2/64)
                    -5K/3+O(H,K\lambda)+o(K).
\end{aligned}                                                      \tag{6}
\]
特别，\(B_6\) 已减 \(F B_5\)，\(B_3\) 尚未减 \(M_0B_5\)。当 \(F\to0\)，
\[
 A_6\to-L,\qquad A_3=D_0-2F/3-\lambda L+
                     O(j,K,H)+o(\delta,F).
\]
计算时 \(\dot V_1=V_1/\omega=-2/3+O(\lambda,K,H)\)，(6) 第二行中 \(K\) 的首项系数是 \(\dot V_1-1\) 在零阶的值。所有展开都未用受限移位假设。

## 2. 排除单位 \(F\)

若 \(F\) 为单位，\(N\to-2F/3\)，故 \(\alpha\) 有极点。置 \(e=1/\alpha\)，则 \(j=eN,\ H=ep\)。
若 \(|d|>|q|\)，则 \(X/d\to F\)，(1) 给 \(p\sim 2d^2F/q\)。由 (2) 有 \(j\sim p\)，故 \(|H|=|pj/N|>|d|^2\)，与 (2) 末行矛盾。若 \(|d|<|q|\)，则 \(p=O(d),\ j/q\to10F/3\)，而 \(H=O(qd)\) 不能平衡 \(2qj\)。

所以 \(\xi=\overline{d/q}\) 为单位。令 \(p_0=\overline{p/(qF)}, j_0=\overline{j/(qF)}\)。有
\[
 p_0=2\xi^2-4\xi/3,\qquad j_0=p_0+2\xi+10/3.
\]
第二式不可能为零，因 \(3\xi^2+\xi+5\) 的判别式为 \(-59\)。故 \(|e|=|q|\)。从 \(X-dF=O(q^3)\) 得 \(s-Fr_0=O(q)\)，且 \(K-\lambda F=O(w)\)。第一商式 (5) 乘 \(e^2\) 得 \(D_0+2F/3\to0\)。由 \(pj=HN\) 和 (2)，
\[
 p_0 j_0=(-2/3)(4\xi^2+2j_0-p_0+8\xi/3).
\]
所以 \(9\xi^4-3\xi^3+22\xi^2-2\xi+10=0\)。这条四次式模 7 不可约，不可能在奇次剩余域有根。

下文 \(F\to0\)。确定 16 个偶目标只需最初 19 个偶截面参数，在 \(K=F=0\) 后余 17。\(D_0,L,U_0\) 是其中三个独立的三角坐标，依次含 \(V_2,L_2,P_6\) 的单位主元。故三者之中任两者同时趋零即矛盾。

## 3. 有界的 \(\alpha\)

由 (1) 至 (4)，\(K=o(\delta),\ \lambda=3d+2q+O(w),\ M_0=o(\delta)\)，并且
\[
 H=O(\delta^2),\quad p=O(\delta^2),\quad j,N=o(\delta),\quad
 F=O(\delta),\quad \lambda D_0=o(\delta).
\]
具体地，在 (2) 末行用 \(j=p+M_0,\ p=\alpha H\) 吸收 \(q\alpha H\)，再用 (4) 末行得 \(F=O(\delta)\)，首行得 \(\lambda D_0=o(\delta)\)。于是 \(M_0,j,N=O(\delta^2)\)。

若 \(|d|>|q|\)，则 \(\lambda/d\to3\)，故 \(D_0\to0\)。(1) 给 \(Xd/q=O(d^2)\)，即 \(X=O(qd)\)，所以 \(F=o(d)\)。由 (4) 得 \(L\to0\)，矛盾。

若 \(|d|\le|q|\)，则 \(X-dF=O(dq^2)\)，故 \(s-Fr_0=O(q)\)。又 \(s=O(1),\ K,M_0=O(q^2)\)，故 \((K-M_0)r_0+\lambda s\to0\)。(5) 给
\[
        U_0=-\alpha L+\alpha^2D_0,\qquad 2L/3=\alpha D_0
\]
在剩余中成立。若 \(|\lambda|=|q|\)，则 \(D_0\to0\) 已足够。否则 \(d/q\to-2/3\)，(4) 给 \(F=o(q)\)，从而 \(p=o(q^2)\)，而 \(H=-wD_0+o(q^2)\)。所以 \(\alpha D_0\to0\)，迫 \(L,U_0\to0\)。矛盾。

## 4. \(\alpha\) 发散，先证明 \(D_0\to0\)

仍用 \(e=1/\alpha\)。记 \(E_6,E_3\) 为 (5) 两个左边乘 \(e^3\)。由 (2) 有 \(K,M_0=o(\delta)\)，由 (3) 吸收 \(qep\) 得 \(H=O(\delta^2)+o(\delta N)\)，更直接地 \(H=4Xd+q(j+M_0)+O(w)\)。由 (4) 首式及 \(M_0=o(\delta)\) 得 \(p,j=O(\delta)\)，所以 \(H=O(\delta^2)\)。

反设 \(D_0\) 为单位。若 \(|d|\le|q|\)，则 \(X-dF=O(d^3,dw),\ s-Fr_0=o(1),\ K-\lambda F=O(w)\)。由 \(E_6=0\) 及 \(B_6\) 为单位，得 \(e=O(w)\)。故 \(H,j=o(w)\)。由 (1) 得 \(qp=o(w)\)，由 (3) 得 \(H=-wD_0+o(w)\)，矛盾。

若 \(|d|>|q|\)，则 (4) 迫 \(|p|=|j|=|d|\)，故 \(|N|>|d|\)，\(|F|=|N|\)。(1) 给 \(X\sim dF,\ |q|=|dF|\)。于是
\[
 s-Fr_0=O\bigl((d^2/q)(F^2+v),d\bigr)=o(1),
 \qquad K-\lambda F=O(d^3,w).
\]
由 \(E_6=0\) 得 \(e=O(d^3,w)\)，与 \(j=eN\) 矛盾。

所以 \(D_0\to0\)。下文可设 \(L\) 为单位。

## 5. \(|d|\le |q|\)

先排除 \(|F|>|q|\)。有 \(N\sim-2F/3,\ X\sim dF,\ p,M_0=O(qF)\)，仍得到第 2 节的 \(p_0,j_0\) 两式，允许 \(\xi=0\)。因此 \(|e|=|q|\)。这里 \(s-Fr_0=o(1)\)，\(K-\lambda F=O(w)\)，故 \(E_6=0\) 给 \(B_6=O(q)\)，即 \(D_0/F\to-2/3\)。在 (3) 末行的括号中除以 \(F\) 取剩余时，\(d,q,K,j,p,H\) 项均严格消失。再得同一不可约四次式，矛盾。

于是 \(F=O(q)\)。由 (1) 至 (4)
\[
 X=dF+O(dq^2),\quad p=O(dq),\quad j=O(q^2),\quad K,M_0=O(q^2).
\]
这里 (4) 先给 \(N=O(q)\)。更精确地 \(X-dF=O(d^2q,vd^3,d^3F^2)\)，
\(K-\lambda F=w(L+o(1))\)。由 \(E_6=0\)，
\[
 e(D_0+2F/3+O(q^2))=w(L+o(1))+e^2(L+o(1)).                     \tag{7}
\]

**若 \(|d|<|q|\)**，则 \(\lambda\sim2q\)，(4) 给 \(D_0=O(q)\)，由 (7) 得 \(e=O(q)\)。从 (3) 得
\[
 M_0=4qF+qN+o(q^2),\quad N=-2F/3+qL/2+o(q),\quad
 ep=2qj+O(dq^2).
\]
若 \(|e|=|q|\)，由 \(p=O(dq)\) 得 \(j=o(q^2)\)，于是 \(N=o(q), F=o(q)\)，矛盾。若 \(e=o(q)\)，则也有 \(j=o(q^2)\)，故 \(4F+N=o(q)\)，特别 \(N/q\) 为单位。由 (4) 得 \(D_0+2F/3=o(q)\)。由 (7) 得 \(d=o(e)\)。这样 \(ep=O(edq)=o(eq^2)\)，不可能平衡 \(2qj\)。

**若 \(|d|=|q|\)**，考虑 \(|e|\ne |q|\)。由 (7) 得
\(|D_0|=\max(|e|,|w/e|)>|q|\)，故 (4) 迫 \(\lambda=o(q)\)。此时 \(F=O(q),\ p=O(q^2)\)。若 \(|e|>|q|\)，则 \(j=O(q^2)\) 迫 \(N=o(q)\)，再由 (4) 得 \(F=o(q)\)。于是 \(p=o(q^2)\)，在 (3) 末行 \(ep=o(e q^2)\) 与 \(wD_0\) 的阶矛盾。若 \(|e|<|q|\)，则 \(ep=o(q^3)\)，而 (3) 中 \(wD_0\) 严格主导，同样矛盾。

**最后 \(|d|=|q|=|e|\)。** 只在本段将 \(d,e\) 换为除以 \(q\) 后的剩余，\(F,D_0,N\) 换为除以 \(qL\) 后的剩余，\(p,j,K,M_0\) 换为除以 \(q^2L\) 后的剩余。另记 \(\lambda=3d+2,\ w=2d\)。由 (1) 至 (4)、(7) 得
\[
 N=-2F/3+\lambda/4,\quad j=eN,\quad p=2d^2 F+2dN,\quad
 K=\lambda F+w,\quad M_0=j-p,\quad D_0=e+w/e-2F/3 .
\]
用 (4)、七组合、三组合及 \(E_3\) 的首项，得四个必要式
\[
\begin{aligned}
 0&=p+2j-3\lambda(D_0+2F/3)/4,\\
 0&=M_0-K-\lambda F+4dF-N+2w/3,\\
 0&=ep-4d^2F-2j+p+w(D_0-2F/3-2d-2/3),\\
 0&=2e^3/3-e^2\{D_0-2F/3-\lambda+(K-M_0+\lambda F)/2\}\\
  &\hspace{8mm}-e\{\lambda(D_0-F)-5K/3+5M_0/3\}+2K\lambda-ep-\lambda M_0.
\end{aligned}
\]
将 \(e\ne0\) 的分母清去，得 \(A_1,\ldots,A_4\)。各自用 \(A_i\ (i=3,4)\) 分别与 \(A_1,A_2\) 消去 \(F\)，再在所得两式间消去 \(e\)。关于 \(d\) 的必要式为 26 及 27 次，gcd 为 1。精确有理计算见程序 limits，不要求结果式的首项在候选点非零。

## 6. \(|q|<|d|\)

余下这个尺度中，\(D_0,F\to0\)，\(L\) 为单位，\(\lambda\sim3d\)。记
\(V_*=v d^2\)，务必保留此项，因为 \(v\) 可以比 \(q\) 大得多。由 (4)，\(p,j=o(d)\)。

**先控制 \(F,D_0\)。** 若 \(|F|>|d|\)，则 \(N\sim-2F/3,\ X\sim dF\)，(1) 给 \(p\sim2d^2 F/q\)。由 (3) 有 \(M_0=O(dF)\)，所以 \(j\sim p,\ |e|=|d^2/q|\)。因 \(H=ep=o(p)\)，(4) 首行使 \(|dD_0|=|p|\)。在 (3) 末行，\(|ep|\) 严格大于 \(|Xd|,|qj|,|qp|,|wD_0|\)，矛盾。因此 \(F=O(d)\)。

若 \(|D_0|>|d|\)，则 \(M_0=O(d^2),\ N=O(d)\)，故由 (4) 得 \(|p|=|j|=|dD_0|\)，\(|e|\ge |D_0|\)。于是 \(ep\) 再次严格大于 (3) 末行其它各项，矛盾。所以 \(D_0=O(d)\)。再由 (4) 及 \(M_0=O(d^2), H=ep\)，得 \(p,j=O(d^2)\)。由 (1) 知 \(X=O(qd),\ F=V_*+O(q)=o(d)\)，故 \(N\sim3dL/4\) 以及 \(e=O(d)\)。此时 \(M_0=o(d^2)\)，由 (3) 有 \(H=O(qd^2)\)。若 \(|e|=|d|\)，则 \(p\sim j\sim3edL/4\)，与 \(ep=O(qd^2)\) 矛盾。因此 \(e=o(d)\)。

### 不能先丢掉三奇项

由 \(p=o(d^2)\) 再看 (1)，得 \(X/(qd)\to-3L/4\)。随后
\[
\begin{aligned}
 F&=V_*-3qL/4+o(q),& K&=-qdL/4+o(qd),\\
 M_0&=dV_*-qdL/12+o(qd),& H&=qd^2L+o(qd^2).
\end{aligned}                                                      \tag{8}
\]
说明最后两式的精度。因 \(V_*=o(d^2)\)，\((\lambda-3d)F=O(qF)=o(qd)\)。将 \(X,K,F,N,w\) 的已知值代入 (3) 第二行，系数是 \(-1/4-3/4+3/2+3/4-4/3=-1/12\)。又 \(D_0=o(d)\)，因为 (4) 中左边为 \(o(d^2)\) 且 \(H=O(qd^2)\)。于是 (3) 末行中 \(4Xd\) 贡献 \(-3qd^2L\)，括号内的 \(-2dL\) 贡献 \(4qd^2 L\)，其余严格更小。

由 \(p=j-M_0=eN-M_0\) 及 (4) 得
\[
 D_0=eL-\frac{775}{576}V_*+O(q)+o(e,V_*).
\]
确切地，将 (4) 首行除以 \(d\)，其左右主项是
\(9eL/4-V_*\) 与 \(9D_0/4+3V_*/2+135V_*/256\)，误差均可纳入上式。第三项来自 \(v\lambda^3\)。由 \(ep=H\) 得第一个平衡式
\[
                3e^2 L/4-eV_*-qdL=o(e^2,eV_*,qd).               \tag{9}
\]

### 精确抵消两条商方程

考虑 \(E_3-dE_6\)。令 \(\mathcal R=\max(|qd|,|e|^2,|eV_*|)\)。将此式除以 \(d\) 后分别取三、二、一次及常数列的贡献，模 \(o(\mathcal R)\) 有
\[
\begin{array}{c|l}
 \text{来自 }\alpha^3 &-17qdL/4\\
 \text{来自 }\alpha^2 &-e(2D_0+71V_*/32)\\
 \text{来自 }\alpha &77e^2L/24\\
 \text{常数列}&0 .
\end{array}
\]
为使误差可查，三次列为
\((2K\lambda-H-M_0\lambda-dK+d\lambda F)/d\)，由 (8) 中两个 \(dV_*\) 的系数精确抵消。二次列用 \(B_3-M_0B_5-dB_6\)，代入 (6) 后除以 \(d\) 给 \(2D_0+71V_*/32+O(q)+o(e,V_*)\)。其中 \(B_3\) 与 \(dB_6\) 各自的 \(15v\lambda^2/64\) 都须保留。一次列中可能很大的 \(r_0\) 只乘 \(K-M_0+dF=-11qdL/12+o(qd)\)，另外 \((\lambda-d)s/d\to-3L/4\)，\(s=X/w\to-3L/8\)。故括号除以 \(d\) 后的剩余为 \((-3+1-11/24-3/4)L\)。常数列用 \(e=o(d)\)。这也说明相减不要求预设 \(V_*/q\) 的上界。程序 large_d 复算所有保留系数。

代入 \(D_0\) 得
\[
                 -17qdL/4+29e^2L/24+17eV_*/36=o(\mathcal R).       \tag{10}
\]
若 \(\mathcal R>|qd|\)，则 (9)、(10) 对 \(e^2L,eV_*\) 的首项是可逆齐次系统，不可能。故 \(\mathcal R=|qd|\)。除以 \(qdL\) 得
\[
          e^2/(qd)\longrightarrow136/45,\qquad
               eV_* /(qdL)\longrightarrow19/15 .
\]
于是 \(|V_*|=|e|>|q|\)。但直接在 \(E_6\) 除以 \(dV_*\)，(8) 及 (6) 给
\[
                         -3+e^2/(2qd)\to0.
\]
这里 \(B_6=O(e)\)，故 \(eB_6=O(qd)=o(dV_*)\)；\(s-Fr_0\sim -V_*/(2q)\)。矛盾。

**核验范围。** [Lean](ReflectionFreeSecond.lean)核验四次式和最后两个比值的非消失条件。[复算程序](reflection_free_second.py)核验系数、不可约性、结果式和末端相消。高低首项的阶界、载体维数及对原位的覆盖是经典证明。本页不涉及五次及以上槽发散的分支。
