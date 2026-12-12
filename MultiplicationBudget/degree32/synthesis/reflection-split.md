> **撤回对完整 B 图的排除结论。** [双除法勘误](reflection-free-rows.md)给出正则反例。旧模型漏掉两个自由系数，下文为历史推导，不能用来删去原纤维中的任何区域。

# 原 B 反射的四次发散项全为偶

**定理。** [反射铅笔](current-parity.md)中，末十二次因子五次及以上各槽整而四次槽有极点的总质量 \(I_4\) 是偶数。特别是
\[
                     N\equiv d_0+I_5\pmod2 .
\]
结合[双方向的二次扭曲](quarter-twist.md)，还得到
\[
             N\equiv I_{\rm sec}+I_5,\qquad
             H_{\rm old}\equiv1+I_{\rm sec}+I_5\pmod2.
\]
这两项的合计仍未定。本文不把原十次铅笔里不同的四次发散小计移到本铅笔。

## 1. 输入、归一和恒等式

使用[低阶平移](reflection-fourth.md)、[任意深度的常数槽](reflection-deep.md)与[平方类障碍](reflection-ratio.md)。只须反设有反射固定、剩余作用恒等、剩余次数奇的一位，满足
\[
 |t|,|\alpha|>1,\quad K=A-2k=o(1),\qquad
  \nu=\min_{a=3,5,7,9} v(T_a)<v(\tau).
\]
这里的 \(>1\) 表示有极点。取 \(v(\omega)=\nu\)，则 \(\omega\) 趋零。奇量顶点号表示先除以 \(\omega\) 再取剩余，偶量在剩余等式中沿用原字母。以下区分 \(\omega\) 与反射参数 \(\tau\)，尤其 \(\tau=o(\omega)\)。

用 \(T_4=T_0=0\) 且 \(P_{10}=0,P_9=AP_{11}\) 的整截面
\[
  Y=T^2 V+TP+R,\quad T=M_*V+L,\quad
  D_*=T+tM_*+sX^2+rX+c,
\]
\[
\begin{aligned}
 M_*&=X^4+kX^2+lX+M,\\
 V&=X^8+AX^6+BX^5+CX^4+HX^3+DX^2+ZX+E,\\
 L&=FX^6+GX^5+IX^4+JX^3+uX^2+vX+w .
\end{aligned}
\]
为避免重名，\(H\) 是 \(V_3\)，\(u\) 是 \(L_2\)。所有首一商余系数均整，奇槽为 \(O(\omega)\)。记
\[
 L'=B-2l,\quad h=H-Al-Bk+2kl,\quad N_7=CP_{11}-P_7 .
\]
保留原域的恒等式
\[
 \begin{gathered}
 2s=\alpha F,\quad 2r=\alpha G,\quad
 \alpha h=P_{11},\quad J=kG+lF+N_7/\alpha,\\
 3B+2l=Y_{29},\qquad
 24h-15K L'=8Y_{27}-7Y_{30}Y_{29}.
 \end{gathered} \tag{1}
\]
若 \(\dot L'=\dot G=0\)，则 \(\dot B,\dot l,\dot H,\dot J\) 都为零，\(Y_{25}\) 迫 \(\dot Z=0\)，于是 \(T_9,T_7,T_5,T_3\) 的点号全零，矛盾。因此有两种情况。

**偶目标的维数预算。** 当 \(F\) 剩余为零时，令 \(z=X^2\)，有
\[
 \begin{aligned}
 V_e&=z^4+2kz^3+Cz^2+Dz+E,\quad W=z^2+kz+M,\\
 T_e&=WV_e+Iz^2+uz-ME,\qquad I=-E-kD-MC .
 \end{aligned} \tag{2}
\]
确定十六个独立偶目标只需要 \(k,M,C,D,E,u\) 六个坐标、\(P\) 的五个偶槽及 \(R\) 的六个偶槽，共十七个。因此只要在这十七个数上得到两个独立限制就矛盾。不必约束所有奇槽或计算完整分支。

## 2. 可复算的余式和投影

用 \(R_i^*\) 表示实际除式所须为零的余式投影行。投影对每一行减去八次项系数乘 \(V\) 的同次槽。如下指定原式，可不依赖对消去误差的猜测。令
\[
 n=sX^2+rX+c,\quad \delta=tM_*+n,\quad Q=\operatorname{quo}_T(M_*P),\qquad
 q=t^2M_*+2tn+s^2-tQ-(sX+r)P_{11}.
\]
则各 \(R_i^*\) 就是
\(R-\delta P+\delta^2V-q(T+\delta)\) 的对应投影。特别是
\[
\begin{split}
0&=R_{11}+2rs-cP_{11}+ksP_{11}+tN_7,\\
0&=2cs-Ft^2-ks^2+r^2+O(1+|t|+|s|+|\omega r|),\\
0&=2cr-Gt^2-ls^2+O(|\omega|(1+|t|+|s|)+|r|).
\end{split}\tag{3}
\]
后两条分别为第十行及第九行减 \(A\) 倍第十一行。另用
\[
       R_7'=R_7^*-A(R_9^*-AR_{11}^*)-BR_{10}^*-CR_{11}^*,
       \quad R_3'=R_3^*-kR_5^*-lR_6^*.
\]
在第七组合中，\(t^2\) 的系数是 \(KG+L'F+P_{11}-N_7/\alpha\)，\(c\) 的系数是 \(N_7\)。在第三组合中三次项除了 \(ht^3\) 还有 \(-4rst\)，**不能删去后者**。

接着用[双除法](reflection-finite-d.md)的商侧投影。令 \(\mathcal B=\beta+2t\)。将不含 \(\mathcal B\) 的两行记为 \(X_6,X_5\)，第三行先减前两行的 \(l,k\) 倍，将不含 \(\mathcal B\) 的部分记为 \(X_\Delta\)。精确等式是
\[
 \begin{aligned}
 0&=\mathcal BF+X_6,\qquad X_6=\alpha^3 K+O(\alpha^2),\\
 0&=\mathcal BG+X_5,\qquad X_5=\alpha^3 L'+O(\alpha^2\omega),\\
 0&=\mathcal B(N_7/\alpha-P_{11})+X_\Delta,\\
 X_\Delta&=\alpha^3(2KL'-h)+\alpha^2 W_2+O(\alpha\omega),\qquad W_2=O(\omega).
 \end{aligned} \tag{4}
\]
这里先以 \(s=\alpha F/2,\ r=\alpha G/2\) 代入。当 \(\dot l=3,\dot B=-2,\bar F=0\) 时，
\[
                   \dot W_2=8(D-Ck+k^3).
\]
[第一份程序](reflection_first_split.py)核验这三行，特别是 \(X_\Delta\) 中 \(t\) 的系数恰为 \(P_{11}-\alpha h\)，无常数槽 \(c\)。程序中只对 \(R_i^*\) 略去整的 \(R_i\) 部分。下面各次除法后它们均严格消失或在列出的误差内。

为说明用到的粗界，记
\[
  a_0=|\alpha|,\quad T_0=|t|,\quad S=|s|,\quad
  Z_r=|r/\omega|,\quad Z_c=|c|.
\]
由第五行的多项式展开
\[
 \left|R_5^*/\omega-t^3L'/\omega+3t^2r/\omega+2ctG/\omega\right|
 \ \le\ \max\{(T_0+S)^2,\ T_0 Z_r,\ S Z_r,\
                |\omega|^2 Z_r^2,\ Z_c(1+S+Z_r)\} \tag{5}
\]
可用任意固定常数放大右边。这里的非阿基米德绝对值对非零常数平凡。

## 3. 第一种情况，\(\dot L'\ne0\)

取 \(\omega=l/3\)，使 \(\dot l=3,\dot B=-2,\dot L'=-8\)。由 (4)，\(G\ne0,\ |\mathcal B|\ge a_0^3,\ S=o(Z_r)\)，故 \(\bar F=0\)，且 (4) 末行给 \(\dot P_{11}=0\)。

**两个大参数的相对尺度。** (3) 最后一行给
\[
             Z_c Z_r=O(T_0^2 Z_r/a_0+S^2+T_0+Z_r).
\]
若 \(Z_r=o(T_0)\)，则 \(Z_c Z_r=O(T_0^2)\)，故 \(ctG/\omega=o(T_0^3)\)。由 (5) 和 \(\dot L'\ne0\)，只能有 \(Z_c\ge T_0^3\)，否则第五行最高项无法抵消。此时 \(Z_r=O(1/T_0)\)，\(S=o(1)\)。在 \(R'_7\) 中除了 \(cN_7\) 外其余项至多为 \(O(T_0^2|\omega|)\)，因此 \(\dot P_7=0\)。下段 (6) 的两条高行立即给出 \(D=Ck-k^3,\ u=kI\)，与偶目标维数矛盾。这个论证没有对 \(c/t^2\) 预加上界。

现有 \(Z_r\ge T_0\)。第九行给 \(Z_c=O(T_0+S^2/Z_r)\)。用第十一行得
\[
 Z_r S=O(T_0+S+S^2/Z_r),
\]
故 \(S=O(T_0/Z_r)\)，\(Z_c=O(T_0)\)。第十行再给 \(|\omega|^2Z_r^2=O(T_0)\)（右边的一次 \(r\) 项也可吸收）。若 \(Z_r>T_0\)，(5) 的 \(-3t^2r/\omega\) 严格主导，矛盾。因此 \(Z_r=T_0\)。令
\(R_*=\overline{r/(t\omega)}\)，则 (5) 给 \(3R_*=-8\)。第九行又给 \(c-t^2/\alpha=O(1)\)。所以 \(2R_*\overline{c/t}=\dot G\)，\(s\) 整。

**奇层的高槽。** 在 \(z=X^2\) 变量上，令 \(L_0=\dot l/3\)，本情况为 1。由 (1) 及 \(F\to0\)，
\[
 \dot V=-2L_0z^2-2kL_0z+Z_1,\qquad
 \dot T=3L_0 V_e+W\dot V+\dot G(z^2+kz)+m .
\]
还有 \(\dot P_{11}=\dot P_9=0\)。展开
\(T_e^2\dot V+(2T_eV_e+P_e)\dot T+T_e\dot P+\dot R=0\)。
在 \(z^{12},z^{11},z^{10},z^9\) 依次解 \(Z_1,D,m,\dot P_7\)，得到
\[
              D=Ck-k^3,\qquad \dot P_7=2(u-kI). \tag{6}
\]
若再有 \(u=kI\)，则 \(z^8,z^7\) 依次解 \(\dot P_5,\dot P_3\)，满足
\[
              k\dot P_5-\dot P_3=P_6-2kP_8. \tag{7}
\]
这两组恒等式在 \(\dot G=0\) 也成立。

**用第三组合消去最后的奇首项。** 在 (3) 第一行除以 \(t\omega\)，第六行除以 \(t^2\)，而 \(R'_3\) 除以 \(t^2\omega\)。因 \(t/\alpha\) 整，\(th/\omega=(t/\alpha)P_{11}/\omega\to0\)。直接得到
\[
 \begin{aligned}
   2R_*s&=\dot P_7,\qquad
   \overline{tK}-3s+kI-u=0,\\
   0&=\dot G(k^3+D-Ck)+2R_*(kI-u-2s).
 \end{aligned}
\]
第二式同时证明 \(tK\) 整。最后一式给 \(u=kI-2s\)，故 \(\dot P_7=-4s\)，与 \(3R_*=-8\) 合用得 \(s=0,\ u=kI,\ \overline{tK}=0\)。[Lean](ReflectionFirstSplit.lean)核验此消元。至此 (6) 和 \(u=kI\) 已经使 (2) 的十七个参数降至十五，足以矛盾。

还可交叉验证第七行。由 (4) 末行乘 \(t/(\omega\mathcal B)\) 及 \(\dot W_2=0\)，得 \(tP_{11}/\omega\to0\)。代回 \(R'_7/(t\omega)\)，主式是
\[
          (R_*+5)(2kP_8-P_6)+k\dot P_5-\dot P_3=0 .
\]
此时 \(tF=2(t/\alpha)s\to0\)，未遗漏高项。由 (7) 得 \(P_6=2kP_8\)。这一额外约束不用于上面的矛盾。

## 4. 第二种情况，\(\dot L'=0\)

此时 \(\dot G\ne0\)，取 \(\omega=G\)。因 \(\dot B=\dot l=\dot H=0\)，现在 \(F\) 的剩余暂不确定。计算点号高槽时用
\[
 \dot V=Z_1,\quad \dot T=W Z_1+z^2+kz+m,\qquad
 T_e=WV_e+Fz^3+Iz^2+uz-ME .
\]
其中 \(I\) 仍为 \(-E-kD-MC\)。\(z^{12},z^{11},z^{10},z^9\) 四行依次按主元解得
\[
              Z_1=-2/3,\quad \dot P_{11}=0,\quad m=M,\quad
              \dot P_7=2\bar F/3 . \tag{8}
\]
计算中保留 \(\dot P_9=A\dot P_{11}\)。

**先证明 \(T_0>a_0\)。** 否则 \(Z_r=a_0\)，\(S=O(a_0)\)，由 (3) 第九行得 \(Z_c=O(a_0)\)，第十一行即给 \(S=O(1)\)。再用第九行有 \(c=t^2/\alpha+O(1)\)，第十行给 \(|\omega|^2 a_0^2=O(T_0)\)。所以 (5) 中 \(-3t^2r/\omega\) 严格主导（\(L'/\omega\to0\)），矛盾。

**五个缩放后的余式。** 以下均回到原域记号，令
\[
  e=1/\alpha,\quad d=\alpha/t,\quad z_0=c\alpha/t^2,\quad
  \lambda=L'/\omega,\quad Y_*=P_{11}/\omega,\quad T_* = N_7/\omega .
\]
\(e,d\) 都趋零。\(z_0\) 的整性先由 (3) 的第九行得到。以 \(s=F/(2e),r=\omega/(2e),t=1/(de)\) 换元。[第二份程序](reflection_second_split.py)以多项式整除验证下列误差，可允许 \(e,d\) 任意相对阶。
\[
\begin{aligned}
 z_0-1&=d^2(l/\omega)F^2/4+O(de),\\
 \lambda&=3d/2+2ez_0+O(de),\\
 K&=(3d/2+2ez_0)F+O(de),\\
 0&=K+\lambda F+Y_*+e(z_0-1)T_*-2dF+O(de),\\
 0&=dF/(2e)-z_0Y_*/d+T_*+kY_* dF/2+O(de).
\end{aligned} \tag{9}
\]
依次来自第九组合除 \(t^2\omega\)、第五行除 \(t^3\omega\)、第六行除 \(t^3\)、第七组合除 \(t^2\omega\)、第十一行除 \(t\omega\)。因此
\[
           K-F\lambda=O(de),\qquad
           Y_*=-(d+4e)F+O(de). \tag{10}
\]

若 \(F\) 是单位，(8) 给 \(T_*\to-2\bar F/3\)。在 (9) 末行，若 \(|d|>|e|\) 则第一项主导，若 \(|d|<|e|\) 则第二项主导。故 \(\xi=\overline{d/e}\) 为单位，满足
\[
                  \xi/2+1+4/\xi-2/3=0,
          \qquad (3\xi+1)^2=-71 .
\]
有理函数标签域中 \(-71\) 不是平方，剩余次数必偶，矛盾。因此 \(F\to0\)。[Lean 代数引理](ReflectionSecondSplit.lean)

**尚需限制两个偶参数。** 置
\[
                 W_0=D-Ck+k^3,\qquad U_0=u-Ik.
\]
由 (4) 有 \(X_6-FX_5/\omega=0\)。乘以 \(e^2\) 后得到
\[
         0=(K-F\lambda)/e-W_0+O(F,K,(B/\omega)\omega^2,(l/\omega)\omega^2,e).
\]
此处余项只需以下两个性质，程序直接检查。第一，在 \(F,K,e,\omega\) 都趋零时为 \(o(1)\)。第二，在 \(F,K,e,B/\omega,l/\omega\) 都为 \(o(d)\) 或 \(O(d)\) 时至多 \(O(d)\)，若 \(B/\omega,l/\omega=O(d)\) 而 \(F,K,e=o(d)\)，则为 \(o(d)\)。后一性质由余项在 \(F=K=e=0\) 后既含 \(\omega\) 又含 \(B/\omega\) 或 \(l/\omega\) 得到。由 (10) 得 \(W_0\to0\)，这是第一个限制。

若 \(|d|\le|e|\)，将第十行除以 \(t\) 得
\[
 0=F(z_0-1)/(de)+d(\omega^2-k F^2)/(4e)+2kP_8-P_6+o(1).
\]
前两项消失，\(P_6=2kP_8\) 给第二个独立限制，矛盾。下面只余 \(|e|<|d|\)。

## 5. 当 \(|e|<|d|\) 时的一阶比较

先有 \(\lambda/d\to3/2,\ K=O(dF,de),\ Y_*=O(dF,de)\)。由 (1) 及 \(8v_{27}-7Y_{30}v_{29}\) 为单位，
\[
   \tau/\omega=O(eY_*,K\lambda)=o(d^2),\qquad
    l/\omega=-3\lambda/8+o(d^2),\qquad
    B/\omega=\lambda/4+o(d^2).
\]
于是 \(H/\omega=kB/\omega+o(d^2)\)，\(J/\omega=k+o(d)\)，并且 \(W_0=O(d)\)。

需把 (8) 的最后一个等式多读一阶。先有 \(T_*=O(F,d)\)。理由是奇层高四行在除以 \(\omega\) 后仍可按单位主元解 \(Z/\omega,P_{11}/\omega,v/\omega,P_7/\omega\)，其中 \(J/\omega\) 暂作为已知量。在 \(F=0,\dot l=\dot B=\dot H=0,\dot G=1,\dot J=k\) 的代入中，(8) 给 \(P_7/\omega=0\)，对任意整偶参数恒成立。偏差为 \(O(F,d)\)。这里非线性奇量不需要假设 \(\omega^2=o(d)\)。在 \(X^{25},X^{23},X^{21},X^{19}\) 四槽中，三个奇系数同时出现时，若其中至多一个来自 \(T_9,T_7,V_5,V_3\)，其余两项最大来自 \(T_5,T_5\) 或 \(T_5,V_1\)，总次数严格小于 19。故所有实际三奇项在除以 \(\omega\) 后均为 \(O(\omega^2d^2)\)。同样 \(M_*V\) 中 \(l\) 与奇系数乘积对偶部带来的偏差为 \(O(\omega^2d)\)。这些界足够保留下一阶。

现在 (9) 最后一行给 \(dF/e=O(F,d)\)，因 \(e=o(d)\) 得 \(F=O(e)\)，即 \(s\) 整。于是
\[
 K=O(de),\quad Y_*=O(de),\quad T_*=O(d),\quad
                   z_0=1+O(d^2).
\]
记 \(\Lambda=\overline{\lambda/d}=3/2\)。取 \(F=o(d)\)，对 (8) 的计算保留 \(L_0=l/(3\omega)=-\lambda/8+o(d)\) 的一次项。此时
\[
 \begin{aligned}
 \dot V&=-2L_0 z^2-2kL_0 z+Z_1,\\
 \dot T&=3L_0 V_e+W\dot V+z^2+kz+m .
 \end{aligned}
\]
这里点号暂指除以 \(\omega\) 后精确到 \(o(d)\) 的系数。可在含 \(L_0\) 的项中代入 \(D=Ck-k^3\)，其余项在 \(L_0=0\) 时给 \(P_7/\omega=0\) 且与 \(D\) 无关。依次解 \(z^{12},z^{10},z^9\) 系数得
\[
         P_7/\omega=2L_0 U_0+o(d),\qquad
                \overline{T_*/d}=\Lambda \bar U_0/4. \tag{11}
\]
程序的 \(\mathtt{tangent}\) 直接取此一次项。

另一方面，以 \(R_6^*-F R_5^*/\omega\) 除以 \(t^2\)，用 (9) 中的大项相消后有
\[
              (K-F\lambda)/(de)=U_0+o(1).
\]
由上节 \(X_6-FX_5/\omega\) 的式子，误差现在为 \(o(d)\)，故
\[
                           \overline{W_0/d}=\bar U_0 .
\]
最后将 \(R'_3\) 除以 \(dt^2\omega\)，把第十一行除以 \(dt\omega\)，分别得
\[
             0=\overline{W_0/d}-\bar U_0-2\bar s,
              \qquad 0=\bar s+\overline{T_*/d}.
\]
核验时 \(ht^3/(dt^2\omega)=Y_*/d^2=o(1)\)。其中 \(-2\bar s\) 正来自 \(-4rst\)。[精确脚本](reflection_second_split.py)的 \(\mathtt{secondary}\) 用独立整变量表示 \(e/d,F/e,K/(de),T_*/d,Y_* /(de),(z_0-1)/d^2,W_0/d\)，先核验各归一式整，再取剩余。

因此 \(s\to0,\ U_0\to0\)。连同 \(W_0\to0\)，得到 (2) 的两个独立限制 \(D=Ck-k^3,\ u=Ik\)，至多十五个参数不能给出十六个独立偶目标，矛盾。两种情况已穷尽。这证明 \(I_4\) 为偶。

**核验范围。** 两个脚本沿用 [reflection_ratio.py](reflection_ratio.py) 的原投影。Lean 只核验两条末端消元链和平方障碍恒等式，完整赋值覆盖、非阿基米德比较和超越次数论证为书面证明。
