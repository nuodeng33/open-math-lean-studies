# J44L　联合空球的 A 端：有限规范旗上只补一个线性退化

**目标与归因。** [J44I](../J44I/README.md) 把完整 B/C 的剩余无界检验压在实际八次因子 D 上。这里对 A 使用规范八次、十二次二级旗 \(D,T\)。[上游有限前缀](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-finite-flag.md) 已有换号除子上的高低投影与赋值估计；[实有限四次因子](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-real-finite-flag.md) 已有支配目标除子的有序实提升上单位性、位移整性与定向不跳。[J44A](../J44A/README.md) 的八次前缀、位移、二次面指标亦有其注明的来源。这里**不重报这些定向结果**，给原系数上的独立推导，直接对任意实际收敛序列，含低靶余维大于一的极限，给有限二级旗的精确关联闭包。

**定理。** 写首一中心化 \(Y=S^2+R,\ S=[\sqrt Y]_+\)。只要求
\[
               (S_0,\ldots,S_{14},R_{15},R_{14},R_{13},R_{12},R_{11},R_{10},R_9,R_7)       \tag{H}
\]
在下文确定的非空 Zariski 开集内（等价地对 \(Y_{7},Y_9,\ldots,Y_{30}\) 加一般性）。若原 A 输出收敛到这样的目标、规范 \(D,T\) 有界，则半差十二次系数 q 有界且离零，均值、半差和末两读出有界。**不**要求原第五门系数有界。收敛子列只须在第五门加 §1 的线性退化，每个这样的点都能真实逼近。紧上部和有界低部、旗集上一致。于是 (H) 与 J44I 一同使用，三图同一目标上只剩 A 的 \(D,T\) 或 B/C 的 D **本身无界**的端尚须控制；这不是整体 proper 或稠密的结论。

## 1　先写出要补的线性退化

沿 [J44P](../J44P/README.md)，\(E=\langle1,X,X^2,X^4\rangle,\ V_8=\{P:\deg P\le8,\ P_7=0\}\)。原式为
\[
\begin{aligned}
 D&=X^8+A X^6+B X^5+\chi X^3,\\
 T&=X^{12}+dX^{10}+fX^9+gX^7+t_6X^6+t_5X^5+t_3X^3,\quad g=\chi+Af+Bd-2AB,\\
 e&=X^4+aX^2+bX,\quad M=(T+\omega D)e+\gamma T+V_8',\quad V_8'\in V_8,\\
 N&=qT+iD+n,\quad n=s e+t,\quad t\in\langle X^2,X\rangle,\quad
 Y=M^2-N^2+\beta T+\mu D\bmod E .
\end{aligned}
\]
半差变号可取 \(q\ge0\)。令 \(x=S_{14},y=S_{13},z=S_{11},\ j=z-3xy/4\ne0\)，并要求 \(R_{15}\ne0\)。因 \(M-S\in V_8\)，
\[
 a=x-d,\quad b=y-f,\quad g=z-af-bd,\quad
 A_*=d-a,\ B_*=f-b,\quad p=A-A_*,\ w=B-B_* .
\]
二元组与 \(X^2,X\) 线性组合通用，记 \(P=(p,w)\)，\(U=(u,v)=(3a-d,3b-f)\)。令
\(\Pi(F)=(F-F_{12}T)_{10,9,7}\)，
\(\Gamma(F)=F_7-AF_9-BF_{10}+(2AB-\chi)F_{12}\)。
高兼容恰为
\[
       \Pi(S-Te)=\omega(p,w,Aw+Bp),\qquad \gamma+\omega=S_{12}-ad .         \tag{1}
\]
所以 \(\omega P\) 总有界。若 \(P=0\) 在极限成立，只需把第一式换成 \(\Pi(S-Te)=(r,t',At'+Br)\)；保留 \(M-S\in V_8\) 及以上全部前缀、半差和真实输出关系。确可动 \(A,B\) 为 \(A+\epsilon r,B+\epsilon t'\)，令 \(\chi\) 保持 g，\(\omega=1/\epsilon\)，\(\gamma\) 按 (1) 取。第七槽只差 \(2\epsilon rt'\)，其余小槽用 \(V_8'\) 调回，N 随 D 连续。若 \(P\ne0\) 则直接恢复 \(\omega\)。因此只待证上述有界性。极限均指靶可一起动，原门守卫可再由稠密源扰动，不能把极限一概报成实际逆。

## 2　全尺度恒等式

置
\[
 H=[T^2/S]_+,\quad J=[TD/S]_+,\quad h_T=\operatorname{res}(T^2/S),
 \qquad h_D=\operatorname{res}(D/e),\quad h=\operatorname{res}(H/e),
\]
其中 res 只取 \(X^{-1}\) 系数。则 \(H_6=A_*,H_5=B_*,H_3=z-2ay-2bx+6ab\)，
\[
 J=e-U+P\bmod\mathbb R,\qquad h=3uv/4+j,\qquad h_D=h-pv-uw+2pw.
\]
记 \(G=i^2/2+qs-q^4/8\)，按根号逐项取正部得到
\(M=S+q^2 H/2+qiJ+G\)。设 \(F=Y-M^2+N^2\)，则模 E
\[
 \begin{aligned}
 W={}&R+q^2(T^2-SH)+2qi(TD-SJ)+i^2(D^2-S)+q^4(S-H^2)/4+2q Tt,\\
 F\equiv{}&W+2qs(Te-S)+2iD n+n^2-q^3i HJ-q^2 i^2J^2-q^2 G H.           \tag{2}
 \end{aligned}
\]
所以 \(W_{15,14,13,11}=0\)。第一行给 \(R_{15}+q^2 h_T+2qi h_D=0\)，故 \(q\ne0\)。由 14、13 槽和 11 槽减 \(f,d\) 倍的前两槽得
\[
\begin{aligned}
 2q t&=-i^2(2P-U)-q^4 U/4+O(1+q^2+q|i|),\\
 0&=i^2(2h_D-h+2pw)-q^4 h/4+O(1+q^2+q|i|).                         \tag{3}
\end{aligned}
\]
此外
\[
\begin{aligned}
0&=\Pi(W-q^3 i HJ)+2s(i-q\omega)(p,w,Aw+Bp)+2i(t_2,t_1,At_1+Bt_2),\\
0&=\Gamma(W-q^3 i HJ),\qquad
 \Gamma(HJ)=h-h_D,\quad \Pi(HJ)_{10,9}=P-U .                          \tag{4}
\end{aligned}
\]
对任意多项式写 \(\pi(F)=(F_6-AF_8,F_5-BF_8,F_3-\chi F_8)\)。先扣 \(F_{12}T\) 再用 \(\pi\)，由 (2) 得
\[
 0=\pi(n^2-q^2 i^2J^2-q^2 G H)+
 O(1+q^4+i^2+q^3|i|+(q+|i|)\|n\|).                                     \tag{5}
\]
系数范数任选；\(s,t\) 亦由 n 有界线性恢复。下文均按收敛子列取极限，字母兼指极限。

## 3　q 无界且 \(i/q^2\) 有界

若 \(|s|\gg q^3\)（此处及下文 \(\gg\) 表示比值趋于无穷），由 (3)、(5) 迫 \(\pi(e^2)=0\)，即 \(D=e^2\bmod E,\ P=U,\ h=h_D=0\)，\(uv\ne0\)。

先设 \(i/q^2\to r\ne0\)。15 槽给 \(h_D=0\)；(3) 排除上述大 s 情形。取 \(s/q^3\to m\)，由 (4) 的 \(\Gamma\) 行除 \(q^5\)，得 \(h=0\)。再由 (3) 得 \(pw=0\)，故 \(P=0\)（\(uv\ne0\)）。但 (4) 前两项除 \(i q^3\) 得
\[
          2(m-r^2-1/2)P+(r^2+3/4)U=0,
\]
这里 \(\omega P\) 有界，矛盾。

只余 \(i=o(q^2)\)。由 (3) 得 \(h=0,\ t/q^3\to-U/8\)，故 \(uv\ne0\)，
\[
       H=e(e-U)\bmod E,\qquad D=e(e-U+P)+h_D X^3\bmod E .
\]
先看 \(s/q^3\to m\) 有限。由 (5) 除 \(q^6\) 得
\[
       \pi((me-U/8)^2-(m-1/8)H)=0 .
\]
令 \(A_0=m^2-m+1/8,\ B_0=3m/4-1/8,\ C_0=A_0+B_0\)。比较 6、5 和扣除 \(e\langle X^2,X\rangle\) 后的 3 槽，
\[
 A_0 P=C_0 U,\qquad A_0 h_D=uv/32,\quad
 P=cU,\quad c=C_0/A_0,\quad 64 C_0 B_0=A_0 .                            \tag{6}
\]
确因余项 \(U^2/64\) 只剩 \(uv X^3/32\)，且 \(h_D=2uv c(c-1)\)。故 c 非零，\(\omega\) 有界。15 槽给 \(i/q\to\eta\) 有限，\(h_T+2\eta h_D=0\)。

若 \(|s|\gg q^3\)，上文已给 \(c=1\)，\(\omega\) 有界。由 (4) 的前两项
\(|s||i-q\omega|=O(q^4+q^3|i|)\)，故 \(i=O(q)\)，\(i/q\to\eta=\omega\)。仍有 \(h_T+2\eta h_D=0\)。可取 \(2s(i-q\omega)/q^4\to\lambda\)；在此情形**以下代数式**约定 \(m=0\)。有限 m 情形则令 \(\lambda=0\)。

把 (4) 除 \(q^4\)，用 (1) 消 \(Te-S\) 后，两种情形同得 \(\Pi(G_*)=0\)，其中
\[
 G_*=\tfrac14\{T(e-U)-H^2\}+(1/4-2m)\omega D e+
       \eta(2mD e-D U/4-HJ)+\lambda D e .                               \tag{7}
\]
令 \(\Gamma_*\) 为 \(\Gamma\) 中 A、B、\(\chi\) 换 \(A_*,B_*,H_3\)。它也消 T，因为 \(g=H_3+A_*b+B_*a\) 且 \(d=A_*+a,\ f=B_*+b\)。有关键消项
\[
 4\Gamma_*(G_*)-(h_T+2\eta h_D)
      =2uv c\big((\omega-\eta)((2-8m)c-1)+4c\lambda\big).                \tag{8}
\]
可直接展开。亦可取 \(\widehat H=e(e-U)\)，\(T=\widehat H e+W_8,\ W_8\in V_8\)，
\(\Gamma_*(G_*)=\operatorname{res}(G_*/\widehat H)\)，
\(h_T=\operatorname{res}(W_8/e)-\omega h_D\)（用 (1) 展开 \(T^2/S\)）。又
\(\operatorname{res}(D/(e-U))=2uv c^2\)，而 \(H^2,HJ\) 除 \(\widehat H\) 无留数，立得 (8)。

若 m 有限用 (6)，\(64 C_0 B_0-A_0\) 与 \((2-8m)C_0-A_0\) 互素，脚本给 Bézout 常数 79。若大 s 则已知 \(\eta=\omega\)。故均有 \(\eta=\omega,\lambda=0\)。固定有限种 c、m 后，形状只剩 \(a,b,\omega\)，其中 \(h=0\)。由 (1) 和固定 \(S_{12}\) 依次解 \(t_6,t_5,t_3\)。此时 (7) 的 \(\Pi\) 前两行对 \(S_{10},S_9\) 的主块为 \(-I/4\)，不读 \(S_7\)，而 \(h_T\) 对 \(S_7\) 的主元是 1（脚本未特化核验）。故三项对至多两自由参数，投影落在 (H) 的真代数子集，排除。这里没有用 \(R_8,R_6,R_5,R_3\) 的一般性。

## 4　\(|i|\gg1+q^2\)

令 \(m_0=i^2/q,\ L=e-P=X^4+l X^2+m X\)，即 \(l=d-A,m=f-B\)。由 (3)、(4)
\[
  t/m_0\to U/2-P,\qquad
  t+sP=O\big(|i|+q^3+q|s/i|\big).                                     \tag{9}
\]
用到了 \(\omega P\) 有界。若 \(|s|\gg m_0\)，则 \(P\to0\)，而 (5) 迫 \(D\equiv e^2\bmod E\)，即 \(P=U,\ h=0\)，与 j 矛盾。因此 \(s=O(m_0)\)。

### 4.1　\(2P-U\to0\)

有 \(P=U/2,\ A=x/2,\ B=y/2\)，(3) 除 \(i^2\) 得 \(2h_D-h+2pw=0\)。这等价于 \(\chi=(z-xy/2)/2,\ h=uv/2,\ h_D=0\)；所以 \(uv\ne0\)。若 q 有界，则 (4) 中 \(\Gamma\) 行除 \(i^2\) 得 \(\Gamma(D^2-S)=0\)，但此式只剩上部标签，对 \(S_7\) 的斜率 \(-1\)，排除。

若 \(q\to\infty\)，则必有 \(s=O(q|i|)\)。否则 (9) 给 \(n/s\to L\)，(5) 除 \(s^2\) 迫 \(\pi(L^2)=0\)，然而其第一槽为 \(-u/2\)。取 \(s/(qi)\to r\)。由 (9)、(5) 除到 \(q^2i^2\) 尺度，得
\[
            \pi(r^2L^2-J^2-H/2)=0 .
\]
这里 \(J=L\bmod\mathbb R,\ H=L^2\bmod E\)，故 \(r^2=3/2\)。以 \(\epsilon=q^2/i\to0\)，由 (3)、(9) 得
\((P-U/2)/\epsilon\to r U/2\)（因 \(t/(qi)\to-rP\)）。而 15 槽给 \(h_D=O(q/|i|)=o(|\epsilon|)\)。令 \((p',w')=P-U/2\)，则
\[
   2h_D-h+2pw=h_D+u w'+v p'+4p'w'.
\]
除 \(\epsilon\) 后极限 \(ruv\ne0\)，与 (3) 除 \(i^2\epsilon\) 矛盾。

### 4.2　\(2P-U\) 极限非零

由 (9)，\(s/m_0\) 极限非零、P 非零、\(n/s\to L\)；(5) 除 \(s^2\) 得 \(D\equiv L^2\bmod E\)。因此
\[
 A=2l,\ B=2m,\ d=3l,\ f=3m,\ \chi=2lm,\quad
 U=3P,\quad h_D=2pw,\quad h=6pw,\quad j=-3pw/4 .
\]
故 15 槽迫 \(q\to0,\ qi\to\kappa\ne0\)，且 \(s/m_0\to-1/2\)。这里 \(\omega\) 有界。下面保留二阶偏差；只取上述首项不足以排除。

换同一旗代表
\[
 D'=D+\operatorname{pr}_E(L^2)=L^2+Z,\quad
 T'=T+(L^3)_8D+\operatorname{pr}_E(L^3).
\]
其中 \(\operatorname{pr}_E\) 只取四个系数，\(Z\) 只含 6、5、3 槽。重写
\[
 N=qT'+i' V+s'L,\qquad V=D'+b_2X^2+b_1X,\qquad
 i'=i-q(L^3)_8,\quad s'=s+O(i).
\]
由 (9) 有 \(t+sP=O(|i|)\)，故 \(b_2,b_1\) 有界。下段暂省撇号，D 指换过的代表，i 与 s 也指新量。令 \(r=i^2/2+qs=o(i^2)\)，则
\[
\begin{aligned}
 M&=S+q^2[T^2/S]_+/2+qi[TV/S]_+ +r-q^4/8,\\
 N^2&=s^2 L^2+2si LV+i^2(V^2-LT)+2r LT+2qi TV+q^2T^2 .               \tag{10}
\end{aligned}
\]
因 \(LV-T\in V_8\)，扣 \(2si T\) 后，余下十二次系数为 \(O(i^2)\)。在低四槽先扣此十二次项乘 T，再取 \(\pi\)，得
\(0=-s^2 Z+2si\,\pi(LV-T)+O(i^2)\)，故 \(Z=O(1/i^2)\)。又
\[
  (V^2-LT)_{15,14,13,11}=(0,Z_6,Z_5,Z_3+2m Z_6+2l Z_5+2Z_6 Z_5).
\]
(10) 在 14 槽的 \(2r(LT-S)\) 斜率为 \(-2p\ne0\)（极限），故 r 有界。

在 12、10、9、7 槽扣 \(2si T\) 再除 \(i^2\)。极限有 \(V=L^2+B',\ B'=b_2X^2+b_1X,\ T=L^3+T_6'\)（\(T_6'\) 只含 6、5、3 槽），所以 \(V^2-LT\) 的 12 槽为零，余三槽也为零，得
\(T_6'\equiv2L B'\bmod E\)。低四槽式随即给
\[
              i^2 Z\ \longrightarrow\ Z^*=4\kappa\,\pi(LB').
\]
回到 (10) 四高行，令 \(J'=[TV/S]_+\) 取极限，必有
\[
 \begin{split}
 0={}&\big(R+2\kappa(TV-SJ')+2r(LT-S)\big)_{15,14,13,11}\\
     &\qquad +(0,Z^*_6,Z^*_5,Z^*_3+2mZ^*_6+2lZ^*_5).                   \tag{11}
 \end{split}
\]
极限变量只有 \(l,m,b_2,b_1,\kappa,r\) 和更换 T 后的一个有界 \(\omega'\)（\(\omega'=\omega-(L^3)_8\)）。七个数却需八个独立条件：\(z=3xm+3yl-12lm\)，接着 \(S-(T+\omega'D)e-\gamma T\in V_8\) 用 12 槽定 \(\gamma\)，再给 \(S_{10},S_9,S_7\) 三个主元，最后 (11) 给四个独立 R 主元。这再次只排掉 (H) 的真代数子集。

## 5　有限 q、i 和收口

现已证明 q、i 有界。15 槽给 q 离零，(3) 给 t 有界。若 \(|s|\to\infty\)，(5) 仍迫 \(D=e^2\bmod E,\ h=0,\ P=U,\ uv\ne0\)。于是 \(\omega\) 有界，(4) 迫 \(i\to q\omega\)（即差趋零），且 \(s(i-q\omega)\) 有界。极限只留 \(a,b,\omega,q,t_2,t_1\) 和这个乘积极限共七个数。(1) 定 \(t_6,t_5,t_3\)，\(h=0\) 一项，(2) 的 15、14、13、11 行四项，加 (4) 的前三行三项；后七项分别以 \(R_{15},R_{14},R_{13},R_{11},R_{10},R_9,R_7\) 为独立主元，排除。

故 \(M,N\) 有界，12、8 槽再给 \(\beta,\mu\) 有界。所有用到的一般性排除都是有限个代数投影维数不足或明确的非零多项式，取其 Zariski 闭包的补即可。若原给定高部在这个开集的紧子集，矩阵或读出有界性失去一致性便有反例序列，故也已排除。另须注意这里的 T 是完整规范十二次式，单凭 D 有界不能直接套用；本项没有声称覆盖所有无限旗。

~~~sh
python3 -B verify-finite-prefix.py
PYTHONPATH="$D/synthesis:$D/a_exchange/boundary_chart:$PYTHONPATH" python3 -B verify-finite-prefix.py --cross
~~~
D 为上面链接的固定上游 ebd7f530 的 MultiplicationBudget/degree32，boundary_chart 在外层则按实路径。python-flint 0.9.0。未特化核验高低分解、关键投影、(8)、Bézout 与 (10) 的主元；另从 16 组原式和 32 份显式双向逼近回代，--cross 做 48 次全 33 槽固定原图比较。实紧性和一般性为经典推导；非 Lean，未将有限点回代当作全称证明。
