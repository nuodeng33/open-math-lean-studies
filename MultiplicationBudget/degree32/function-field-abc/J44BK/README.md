# J43/J44　A 的无界半差与同靶两侧保护：一个二次曲线上的四次检验

用 [J44BJ](../J44BJ/README.md)（5b874486c0a9b203c8b1f79e9442ae6e28ad7e49）和 [J44BI](../J44BI/README.md) 的记号：
\[
 E=\langle1,X,X^2,X^4\rangle,\quad
 Y=S^2+R\bmod E,\quad S=[\sqrt Y]_+=X^{16}+\sum_{i=0}^{14}S_i X^i,
\]
\[
 \deg R\le15,\quad \tau=R_{15},\quad
 F=(S,R_{14},R_{13},R_{12},R_{11},R_{10},R_9,R_7),\quad
 l=(R_8,R_6,R_5,R_3).
\]
首一 32 次，31 槽为零。保留同一个 27 槽目标。下标表次数，res 取无穷远展开中 \(X^{-1}\) 系数。设
\[
 x=S_{14},\quad y=S_{13},\quad z=S_{11},\quad j=z-3xy/4,\qquad
 I=R_{14},\quad J=R_{13},\quad P=IJ,\quad p=3(xJ+yI)/4-R_{11}.
\]

## 1　结论

1. 对**所有**满足
\[
                 \tau=0,\qquad 13p^2+12Pj\ \ge 0                         \tag{1}
\]
的目标，均有 \(Y\in\overline{\mathcal A}\)，其中 \(\mathcal A\) 是原 A 真六门的实像，闭包取完整实目标空间。(1) 在零面只读六个标签，其余二十个都不受限。没有要求 BI 的四次式 \(Q(\alpha)=\operatorname{res}\sqrt{S-\alpha (R-\tau X^{15})}\) 有任何正根。下文另给 (1) 外也能用的条件。
2. 以下二次曲线检验只需 F。每个通过守卫的实角都给出一个指定符号的 τ 半侧：对于任意紧低槽集，充分靠近该 F、τ 充分小且取该符号的**每个**同靶都有正则 A 真逆。一般 F 在 (1) 内至少有两个不同实角；它们的半侧可以相同。若有两个角给出**相反**半侧，再有 \(yj\operatorname{res}\sqrt S\ne0\)，则有 \((F,0)\) 的一个 23 维开邻域 \(\mathcal O\)，
\[
       \mathcal O\times\mathbb R^4
          \ \subset\ \operatorname{int}\overline{\mathcal A\cup\mathcal B}.      \tag{2}
\]
只一号时也可外接 BJ，在该**开半侧**给 (2)；在 \(\tau=0\) 只保证闭包，不保证内点。§5 给出不改变 Q 的倾斜，使两号同时出现；有整开片上 Q **无正根**而 (2) 成立。
3. 此处不把无界源参数算作原图逆；\(\tau=0\) 本身只按闭包陈述。未断言任意高部、任意 \(\tau\) 都能覆盖，亦未证共同开缺口。是经典证明及精确算术复核，非 Lean。

**来源和区别。** 普通 A 图与首一平方根回读沿 [J44AA §2](../J44AA/README.md)、[J44AE §2](../J44AE/README.md) 及 [上游 A 位移式](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-shift-high.md)。[A 余式方向墙](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-high-norm.md) 在反演 τ 后研究半差的范数平方类，不是此处 τ 趋零的存在性。BI 令十二次半差首系数 q 等于零且源有限；本页相反，令 q 非零趋零且**四次半差系数按 \(1/q\) 发散**。结果来自同一 27 槽的消项、角条件和真门恢复，不依赖猜测各图全局度数。

## 2　先写可回读的实际扰动，不在无穷远猜实点

用标量
\[
        a,b,m,n,u,\omega,k,r,\ c_8,c_6,c_5,c_3,\ \epsilon,\qquad
        u\ne0,\quad \sigma=1/(2u).
\]
置
\[
\begin{split}
 e&=X^4+aX^2+bX,\qquad P_4=X^4+mX^2+nX,\quad C=c_6X^6+c_5X^5+c_3X^3,\\
 D&=X^8+AX^6+BX^5+\chi X^3,\qquad
 (A,B,\chi)=(2m,2n,2mn)+\epsilon(c_6,c_5,c_3),\\
 d&=x-a,\quad f=y-b,\quad g=z-af-bd,\quad
 \mu=S_{12}-ad,\quad\gamma=\mu-\omega,\\
 T&=X^{12}+dX^{10}+fX^9+gX^7+t_6X^6+t_5 X^5+t_3 X^3,\qquad U=T+kD .
\end{split}
\]
有一个旗方程
\[
                      g=\chi+Af+Bd-2AB.                                 \tag{3}
\]
取 \(t_6,t_5,t_3\) 使 \(S-(T+\omega D)e-\gamma T\in V_8\)，其中 \(V_8\) 是至多八次缺七次的空间；依次读 \(10,9,7\) 槽，主元一。首项、14、13、12、11 槽已按定义匹配。要求
\[
                h=\chi-A(f-B)-B(d-A)+2(d-A)(f-B)\ne0,\qquad
                h_e=\chi-Ab-Ba+2ab\ne0.                                \tag{4}
\]
现在定义**在零处也正则**的多项式输出（参数 u 已反演）
\[
\begin{split}
 M &= S+\sigma+\epsilon [U^2/S]_+/2-\epsilon^2/8,\\
 Y' &= M^2-\epsilon U^2-2\sigma P_4 U+\sigma^2 C+rT+c_8D\pmod E .         \tag{5}
\end{split}
\]
\([U^2/S]_+\) 首一八次缺七，故 \(M-(T+\omega D)e-\gamma T\in V_8\)。展开 (5) 时 16 槽的 \(2\sigma\) 和 \(\epsilon^2/4\) 各有抵消；\(Y'-S^2\) 次数至多 15，且
\[
                 (Y'-S^2)_{15}=-\epsilon\,\mathcal L,\qquad
                    \mathcal L=\operatorname{res}(U^2/S).                \tag{6}
\]

对 \(\epsilon>0\) 取 \(q=\pm\sqrt\epsilon\)：
\[
     N=qU+(\sigma/q)P_4,\qquad
     Y'=M^2-N^2+rT+(c_8+\sigma^2/\epsilon)D\bmod E .
\]
这是因 \(D-P_4^2=\epsilon C\bmod E\)。四次发散产生的平方由**同一**八次读出消掉。前三门给 \(X^2,X^4,D\)；(3) 及 (4) 分别保证第四、五门能读 T、M，具体三角式见 BI §2。N 在 T、D、E 的张成中，第六门乘 \(M+N,M-N\)，加真实末读出。这样即使七个高部余槽和四个低槽均任意给定，求解时也没有遗漏任何一个。 \(\epsilon<0\) 不用于真解。

## 3　在零面上消掉十一条余槽，留下实角和横向符号

先取 \(P\ne0,\epsilon=0\)，此时 \(D\equiv P_4^2\bmod E\)。把 (5) 的右端减 \(S^2\)，得
\[
                    (S-P_4U)/u+\sigma^2 C+rT+c_8D\bmod E.                \tag{7}
\]
其 14、13、11 槽依次给
\[
       m=a-uI,\quad n=b-uJ,\qquad R_{11}=If+Jd .
\]
因此设 \(a=x/4+(p+v)/(2J),\ b=y/4+(p-v)/(2I)\)。以
\[
             t=Pu-2p/3,\qquad \Delta=p^2/9+Pj/3
\]
为新坐标和常量。代入 (3) 恰得
\[
 v^2=2t^2+\Delta,\qquad
 h=(2/P)\{(Pu)^2-4pPu/3-4Pj/3\},\qquad h_e=2Pu^2 .                    \tag{8}
\]
在 \(v\ne0\) 上，任一号 v 均可随 t 解析跟踪。上面的每步消元都是可逆的局部换元。

置
\[
 \begin{aligned}
 F_1&=A+a-d,\qquad F_2=B+b-f,\qquad c=R_{12}-Id,\\
 U_1&=R_{10}-J f-cd,\qquad U_2=R_9-Ig-c f .
 \end{aligned}
\]
由 12 槽得 \(r=c-(\mu-k)/u\)。代入 \(10,9\) 槽有
\[
 \binom{U_1}{U_2}=\frac{\omega-k}{u}\binom{F_1}{F_2}+ k\binom I J,\qquad
                 JF_1-IF_2=4v .                                         \tag{9}
\]
确因 \((De-T)_{10,9}=(F_1,F_2)\)，\(DP_4-T\) 的对应向量还要减 \(u(I,J)\)。记住
\[
 t_6=S_{10}-bf-\mu d-\omega F_1,\qquad
 t_5=S_9-ag-\mu f-\omega F_2.
\]
同两式的 7 槽都等于其 9、10 槽按 A、B 所作的组合，故最后的 7 槽即
\[
             R_7=H(t,v):=I t_5+J t_6+cg+A U_2+B U_1.                   \tag{10}
\]
这里“同两式”指 \(De-T,DP_4-T\)，等式由 (3) 得出。解完后，8 槽以主元一求 \(c_8\)，6、5、3 槽分别以 \(\sigma^2\) 为主元求 \(c_6,c_5,c_3\)，因为 \(\epsilon=0\) 时 D 不受它们影响。

**实角检验。** 取 (8)、(10) 的任一实点，要求 \(uvh\ne0,\ dH/dt\ne0\)（沿 (8)），且 \(\mathcal L\ne0\)。\(\mathcal L\) 不读 l，可以直接用 (6) 或下式：
\[
 \begin{split}
 h_*&=\operatorname{res}(S/e^3)=z-3(xb+ya)+12ab,\\
 \mathcal L&=\operatorname{res}(S/e^2)-2\gamma h_*+2(k-\omega)h_e .         \tag{11}
 \end{split}
\]
确因 \(S-(e+\gamma)(T+\omega D)\in V_8\)，将 U 写成 S 除以 \(e+\gamma\) 加 \((k-\omega)D\) 及 \(V_8/(e+\gamma)\) 的项。在 \(U^2/S\) 中，后项的直接交叉只读 \(V_8/(e+\gamma)^2\)，留数为零；平方的 \(D^2/S\) 项也缺负一次。其余即 (11)。

全部主元连同 (6) 的 \(-\mathcal L\) 均非零。具体地，在 \(\epsilon=0\) 以 (5) 的余槽及旗残差
\((14,13,11,g-\chi-Af-Bd+2AB,12,10,9,7,8,6,5,3,15)\)
为行，以 \((m,n,a,b,u,\omega,k,r,c_8,c_6,c_5,c_3,\epsilon)\) 为列，行列式为
\[
   u^{-2}\cdot(2P)(-6v/P)\cdot(-1)(4v/u)\cdot P H'(t)\cdot\sigma^6\cdot(-\mathcal L)
      =-3P v^2 H'(t)\mathcal L/(4u^9).
\]
这里 \(2P\) 来自 \((a,b)\) 换成 \((If+Jd,v)\)，负号来自把 r 移到 u 前，\(H'\) 沿 v 的分支取。对给定 F、l 附近的所有目标，用 (3)、(5) 的十二条余槽作十三元隐函数，得到
\[
                    \epsilon=-\tau/\mathcal L_{\rm moving}.
\]
其中分母在极限有 (11) 的非零号，且在求出的同一组参数上取值。因此当 \(\operatorname{sgn}\tau=-\operatorname{sgn}\mathcal L\) 时是实际 A 真逆，带号 q 在穿孔域任取其一均给光滑右逆，故普通有序图 27 阶 Jacobian 可逆。若 l 在任一紧集上变化，可用有限覆盖得共同的 F 邻域与 τ 半宽；无需在 \(\epsilon=0\) 上对 q 开方。对无界 l 的接合按 BJ 联合外区：只要 \(yj\operatorname{res}\sqrt S\ne0\)，在略大的紧高邻域已有统一外界，内球取上面有限覆盖，得 (2) 或其单侧版。

## 4　四次实根的保证，不靠浮点挑角

在 (8) 上有消项
\[
                 H=g_0+B_*t+C_*\,\frac{t^2-pt-\Delta}{v}.              \tag{12}
\]
常数 \(g_0,B_*,C_*\) 由 (9)–(10) 定义即可：用 \(v^2=2t^2+\Delta\) 约化，
\((H(t,v)+H(t,-v))/2=g_0+B_*t\)，
\(v(H(t,v)-H(t,-v))/2=C_*(t^2-pt-\Delta)\)；脚本未特化精确检查这两式及
\[
                \partial_{R_{10}}C_*=1/I,\qquad
                \partial_{R_{12}}B_*=-p/P .
\]
三常数不读 \(R_7,S_7\)，一般有 \(C_*(2B_*^2-C_*^2)\ne0\)，这里 \(B_*\) 不随 \(R_{10}\) 变化。令
\[
   L(t)=R_7-g_0-B_*t,\quad Z(t)=t^2-pt-\Delta,\qquad
   \Pi(t)=L(t)^2(2t^2+\Delta)-C_*^2 Z(t)^2 .                             \tag{13}
\]
在 \(LZ\ne0\) 上，**任何**实根都以 \(v=C_*Z/L\) 给真实角，没有多计根号。一般 F 时，所有实根都通过 §3 守卫。确实可先取 \(\Delta\ne0\) 且 Z 与 \(2t^2+\Delta\) 互素（例如 \(p=0,Pj=1\)），使复仿射二次曲线光滑几何整，H 是非常值有理函数。它在 \(v=0\) 上有极点。先删去有限个 \(R_7\)：有限临界值，以及 \(Z=0,u=0,h=0\) 处的有限像。故 \(dH/dt\ne0\)，(13) 对应简单根。最后 \(\mathcal L\) 在各点对 \(S_7\) 斜率一，由 (11) 再删有限个值。以上删集均可在 F 上取真代数闭集，不删 l，亦不声称包括 \(P=0\) 在内的特殊标签仍可照这些公式除法。

下列条件至少一条成立，就有至少两实根：
\[
                     13p^2+12Pj>0,\qquad 2B_*^2>C_*^2 .                 \tag{14}
\]
取一般 F。若首项系数 \(2B_*^2-C_*^2>0\)，在唯一的 L 零点 \(\Pi<0\)，故左右各有一根。否则首项系数为负，仅须在第一条件下使 \(\Pi>0\) 一次。此时
\(p^2+4\Delta=(13p^2+12Pj)/9>0\)。取 Z 的与 p 同号且绝对值较大的根 \(t_0\)（p 为零时任取），则
\[
                       2t_0^2+\Delta=t_0(3t_0-p)>0.
\]
故 \(\Pi(t_0)>0\)，也得两根。取两根并不等于两种 τ 侧，见下节。

于是第一条件的一般 F 满足 §1 的零面结论；再用闭性即得 (1)，因为 p 可用 \(R_{11}\) 任意微调，等号点也能逼近，\(P=0\) 不例外。第二条件在 \(P\ne0\) 上同样可放宽为 \(2B_*^2\ge C_*^2\) 以得闭包：若等号且两系数非零，可先微调 \(R_{10}\) 使 \(|C_*|\) 变小；若两系数同零，先微调使 \(p\ne0,B_*\ne0\)，同步由 \(R_{10}\) 继续保持 \(C_*=0\)。这里闭包允许高标签微动，不把二十个自由标签的结论误写成不动高部时的纤维内逼近。

## 5　不动 BI 的 Q 时，从一侧换到两侧

作变动
\[
           (S_9,S_{10},S_7)\ \longmapsto\
           (S_9,S_{10},S_7)+\lambda(J,-I,(xJ-yI)/2).
\]
此时 (8)–(10) 的实角、主元与 Q 全部不变。Q 的验证可由平方根递推；(10) 中的动项是 \(I\, dS_9+J\,dS_{10}\)，为零。反之由 (11) 有
\[
                \mathcal L\ \longmapsto\
                \mathcal L+\lambda\{(xJ-yI)/2-2aJ+2bI\}
                       =\mathcal L-2v\lambda.                           \tag{15}
\]
例如两个 v 异号，则在这条直线的两尾，两个不变的角都给出相反的 τ 半侧。若只知 v 不同，可再独立平移 \(S_7\)（这一步改变 Q）。两个 \(\mathcal L\) 因此能在不改角的前提下独立取值。一般 F 下，同一 \(R_7\) 的不同角确有不同 v：否则 t 只可能换成 \(-t\ne t\)，由 (12) 要求 \(B_*v=pC_*\)。先取 \(B_*\ne0\)，这只给有限个角，可由 \(R_7\) 避开。特别，固定其余参数后，当 \(S_7\) 向与 P 反号一侧足够远时，Q 的首系数与此号相同，整个正半轴上就无根；此后仍可选 \(\lambda\) 使两个 \(\mathcal L\) 异号（两个零阈值至多在一个 \(S_7\) 处相等，斜率同号时在两阈值之间取点，异号时在外取点）。若要求 (2) 的高守卫，先取 \(yj\ne0\)，移动 \(\lambda\) 不改变 \(\operatorname{res}\sqrt S=Q(0)\)。

**有理校准和反向检查。** 取
\[
 x=y=I=J=1,\qquad j=1,\quad p=0,\quad
 S_{12}=R_{12}=R_{10}=R_9=0,\quad R_7=-37/32,\quad
 S_9=\lambda,\quad S_{10}=-\lambda,\quad S_7=-40.
\]
则
\[
 64Q(\alpha)=-10\alpha^4+18\alpha^3+9\alpha^2+5\alpha-1265 .
\]
在 \([0,3]\) 直接用 3 估计正项，在 \([3,\infty)\) 除以 \(\alpha^4\) 比较，均严格负。故由 BI §2，零面上此处 \(q=0\) **有限模板确实没有逆**，不是只说充分判据不适用。此时
\[
 v^2=2u^2+1/3,\qquad
 H=-37/32+(5/8)(u^2-1/3)/v .
\]
得到 \(u=\pm1/\sqrt3,\ v=\pm1\) 四点，均是沿曲线的简单解，\(h=-2,h_e=2/3\)。注意本例 (13) 合并了不同 v，重根不作简单 t 根使用，而是按 (8)、(10) 两行检查。若 \(v=1\)，
\(\mathcal L=-2\lambda-40+123/32\pm25\sqrt3/36\)；若 \(v=-1\)，
\(\mathcal L=2\lambda-40-21/32\pm25\sqrt3/12\)，号随 u。取 \(\lambda=40\) 即给两侧和 (2)，对所有未列 S 标签都成立，宽度可各自不同。严格无正根与两侧的横截性都在高开片上维持。若取 \(\lambda=0\)，同一组四点全只给 \(\tau>0\)；这是不能仅凭角数宣称双侧的实证，不意味着另一侧缺少其它电路。

## 6　复验

同目录运行
```bash
python3 -B verify-polar-conic.py --cross
```

主脚本用 SymPy 1.14，附加 --cross 用 python-flint 0.9。精确核 (8)–(12)、(15)、有理校准及 BI 无正根；交叉核从四个有理源边界直接算 (5)、(6)、(10)、(11)，分别在 \(q=\pm1/128\) 检查原 A 全部 27 个输出和 27 列原有序 Jacobian。八个行列式用于检错，不替代任意紧低槽和两侧的隐函数证明。外区引用 BJ §5，不在本页重复上游大 K 证书。
