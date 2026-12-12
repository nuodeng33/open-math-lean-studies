# 完整四次窗口的两个大尺度排除

研究第一次反射中，\(D_*\) 五次及以上槽整、四次槽 \(t\) 有极点的区域。反射固定且在剩余域作用恒等是以下唯一的对称性假设。其它位模二无贡献。

**定理。** 使用[完整十一行](reflection-free-rows.md)的截面
\[
 T_4=T_0=P_{10}=0,\quad P_9=AP_{11},\qquad
 D_*=T+tW+sX^2+rX+c .
\]
则 \(s=O(t),\ r=O(\omega t),\ c=o(t^2)\)。同时 \(D_{*,10}\) 满足 \(8\bar D_{*,10}=3Y_{30}\)，奇高方向早于 \(\tau\) 出现。最后两个条件的证明包括第 5 节的必要分支区分。\(s,r\) 全程独立。

## 1. 行与误差的统一形式

取 \(\omega\) 的阶为 \(\tau,T_9,T_7,T_5,T_3\) 的最小阶。由[三次整性](reflection-fourth.md)和规范可知所有截面量整，奇槽为 \(O(\omega)\)。反射不动性给 \(\omega\to0\)。本页为节省点号，在原域内作如下除法
\[
 b=B/\omega,\quad l_0=l/\omega,\quad g=G/\omega,\quad
 H=h/\omega,\quad j=(J-kG-lF)/\omega,\quad
 P'=P_{11}/\omega,\quad N=(CP_{11}-P_7)/\omega,\quad r_0=r/\omega .
\]
其中 \(J=L_3,\ h=\chi-Al-Bk+2kl\)。同时设
\[
 K=A-2k,\quad \lambda=b-2l_0,\quad
 P'=\alpha H,\quad N=\alpha j,\quad
 24H-15K\lambda=(8Y_{27}-7Y_{30}Y_{29})/\omega.
\]
最后一个恒等式的右端在 \(\omega=\tau\) 时是单位。
令 \(\mathcal U\) 依次为 \(P\) 的六、五、三投影槽，第三再减 \(k,l\) 倍的第五、六槽，奇行除以 \(\omega\)。三个槽分别含有 \(P_6,P_5/\omega,P_3/\omega\) 三个三角主元。用 \(\mathcal B=\beta+2t\) 表示相应的八次常数参数。

从[双除法的商侧](reflection-free-rows.md)取相同组合，有
\[
\begin{split}
0={}&\mathcal U+\mathcal B\,\mathcal M
     -\alpha (s,r_0,K r_0+\lambda s)
     +\alpha^3(K,\lambda,2K\lambda-H)+O(\alpha,\alpha^2),\\
 &\mathcal M=(F,g,j-P').
\end{split}\tag{1}
\]
这里的 \(O(\alpha,\alpha^2)\) 是系数整的两项，与 \(s,r,t,c,\mathcal B\) 无关。故若这些整系数的剩余已由高截面确定，可用 (1) 直接回读 \(\mathcal U\)。

[行展开](reflection_free_wide.py)使用原投影余式。第九行先减 \(A\) 倍第十一行，再将第七行减去 \(A,B,C\) 倍的新第九行、第十和第十一行。三个低行先做相同的第三组合，再各用十、九行消去 \(cs,cr\) 项。奇行除以 \(\omega\)。有
\[
\begin{aligned}
0&=2sr_0+(ks-c)P'+tN+O(1),\\
0&=2cs-Ft^2-ks^2+\omega^2r_0^2+O(1,t,s,\omega^2r_0),\\
0&=2cr_0-gt^2-l_0s^2+O(1,t,s,r_0),\\
0&=cN+(Kg+\lambda F+P'-j)t^2-2t(sg+r_0 F)+O(1,t,s,r_0).
\end{aligned}\tag{2}
\]
第七组合的 \(s\) 线性系数在 \(P'=N=0\) 的剩余为 \(bP_8-P_5/\omega\)。低三行的形式为
\[
\begin{aligned}
0={}&(K,\lambda,H)t^3-(3s,3r_0,0)t^2-(0,0,4sr_0)t\\
 &+ct(-2F,-2g,P'-2j)-c\mathcal U-s^2\mathcal M+\mathcal E .
\end{aligned}\tag{3}
\]
\(\mathcal E\) 为整系数线性组合，单项只取 \(1,t,s,r_0,t^2,ts,tr_0,sr_0\)。第五行的 \(ts\) 系数为 \(2bF-2J/\omega+2P'\)。这里关键在于没有 \(r_0^2\)，不要求 \(r_0\) 先验有界。整截面余式贡献落在常数项。

## 2. 若二次位移增长更快

反设 \(|s|>|t|\)。先有 \(|r|,|c|=O(|s|)\)。否则若 \(r\) 比 \(s\) 大，原第九组合给 \(c=O(s^2/r,1)\)，第十行的 \(r^2\) 严格主导。若只有 \(c\) 比 \(s\) 大，则第十行的 \(2cs\) 主导。第十一行随后给 \(r_0=O(1)\)。从 (3) 第一行除以 \(st^2\) 得
\[
        sF/t^2\longrightarrow-3.
\]
所以 \(U=t^2/s\) 整。由 (2) 第三行得 \(l_0=O(1/s)\)，由 (3) 第二、三行得 \(g,j-P'=O(t/s)\)。因此 \(g/F,(j-P')/F=O(1/t)\)。

若 \(\tau=o(\omega)\)，则 \(3b+2l_0=Y_{29}/\omega\to0\)，从而 \(b\to0\)，再由 \(Y_{27}\) 得 \(\chi/\omega\to0\)。由 \(g\to0,Y_{25}\) 得 \(V_1/\omega\to0\)，于是 \(J/\omega\) 和 \(T_3/\omega\) 剩余相同。\(Y_{23}\) 给 \(P'+2J/\omega\to0\)，但 \(j-P'\to0\)，矛盾。故可取 \(\omega=\tau\)，且 \(b\) 为单位。

现在证明 \(\alpha s\) 整。否则 (1) 按 \(\max(|\alpha s|,|\alpha|^3)\) 归一。第一行使 \(\mathcal B F\) 不超过此尺度，故后两行中的 \(\mathcal B\) 列在此尺度上消失。第五行的立方项因 \(\lambda\) 为单位而必较小，于是第三组合中只剩 \(-\alpha\lambda s\) 严格主导，矛盾。于是 \(\alpha\to0,\ P',N\to0\)，且 \(\mathcal B F\) 整，故 \(P_5/\omega-bP_8\to0\)。

在 (3) 第五行除以 \(st\)，在 (2) 第七组合除以 \(s\)，置 \(G_1=\overline{sg/t}\)。得
\[
       F=-3U,\qquad G_1=bU+2bF,\qquad U(bF-2G_1)=0
\]
在剩余域成立。此处 \(cN/s\) 消失，\(t g=U(sg/t)\) 必须保留。[Lean](ReflectionWideShift.lean) 的 first_shift 给 \(U=0\)。于是 \(F\to0\)。现在截面数据至多 37 量，其中 \(V,W,L\) 有 \(7+3+7-2=15\) 量，\(P\) 十量，\(R\) 十二量。\(T_4=T_0=0\) 已用于解 \(L_4,L_0\)。七个独立限制分别是
\[
 l_0=F=g=J/\omega=P'=P_7/\omega=P_5/\omega-bP_8=0
\]
在剩余域成立。这至多留下 30 个参数，不能决定 31 个独立一般标签。故 \(s=O(t)\)。Lean 文件另有一个备用的 \(-5\) 平方障碍，以上证明不依赖该额外计算。

## 3. 三个公共比例

已有 \(s=O(t)\)，若 \(|r_0|>|t|\)，第九组合给 \(c=O(t^2/r_0,1)=o(t)\)。于是 (3) 第二行的 \(-3r_0t^2\) 严格主导，矛盾。置
\[
        X=s/t,\quad Z=r_0/t,\quad q=c/t^2 .
\]
前两个量皆整。若 \(|q|\ge1\)，则从 (2) 依次有
\[
 s,r_0=O(1/q),\quad P'=O(1/(qt)),\quad N=O(1/q).
\]
由 (3) 得
\[
 2q\mathcal M=(K,\lambda,H)-(q/t)\mathcal U+O(1/t).
 \tag{4}
\]
这是原域式，第三行已吸收 \(qP'\)。当 \(q\) 为单位时还有
\[
 K=2qF,\ \lambda=2qg,\ H=2qj,\qquad
               Kg+\lambda F-j+qN=0                         \tag{5}
\]
在剩余成立。

**反复使用的奇层计数。** 若 \(\tau=o(\omega)\)，则 \(3b+2l_0=0\) 在剩余中成立。当 \(\lambda=0\) 且 \(g=j=P'=0\) 时不可能有非零方向。因为 \(b=l_0=0,\ H=0\)，遂按 \(Y_{25},Y_{23}\) 依次得全部方向消失。若 \(\lambda\ne0\)，可归一为 \(b=-2,l_0=3\)，有 \(\lambda=-8,\ H=-5K\)。用[末因子计算](reflection-free-finite.md#4-奇方向自发出现且-c0)中式 (5)，在 \(F=j=P'=N=0\) 时，\(D=V_2\) 及 \(J_1=L_2\) 可依次解出。这是因为 \(n=J/\omega=kg\) 且 \(P_{10}=0\)。偶截面起始为 \(8+5+6=19\) 量，扣去 \(F,D,J_1\) 后余 16。再有 \(K=0\) 即降至 15，矛盾。若 \(g=0\)，则方向已由其余高量确定，\(z^8\) 的奇方程唯一回读 \(P_5/\omega\)，它与 \(P_6\) 无关。确实此行中 \(P\) 乘 \(\dot T\) 时只有 \(P_8\) 达到八次，\(T\dot P\) 的五次奇槽主元为 1。

**\(q\) 为单位。** 若 \(H\ne0\)，则 \(\alpha\to0\)，故 \(N=0\)。由 (5) 得 \(H=2K\lambda\)，两因子都非零。若 \(H=0\) 且 \(\alpha\) 整，则同理 \(K\lambda=0\)。若 \(H=0\) 且 \(\alpha\) 有极点，(1) 要求 \(\mathcal M\) 与 \((K,\lambda,2K\lambda)\) 在剩余域张成至多一维空间。这是将 (1) 除以 \(\alpha^3\) 或在 \(\mathcal B/\alpha^3\) 有极点时除以 \(\mathcal B\) 得到。由 (5) 再得 \(K\lambda=0\)，\(N=0\)。

若 \(\tau=o(\omega)\)，则 \(24H-15K\lambda=0\)，从而 \(H=K\lambda=0\)。当 \(\lambda=0\) 时由 (5) 无非零方向。当 \(\lambda\ne0\) 时有 \(K=F=j=P'=N=0\)，由前面的奇层计数排除。

若 \(\omega=\tau\)，则 \(H=2K\lambda\ne0\)。从 37 量开始，加上 \(q,\mathcal B\) 的剩余，\(\mathcal B\) 因 \(F\ne0\) 和 (1) 而整。(5) 解 \(F,g,J/\omega\)，\(H=2K\lambda\) 解 \(\chi/\omega\)，\(P'=N=0\) 解两行，最后 (1) 给 \(\mathcal U\) 三行，合计 \(37+2-9=30\)，矛盾。

## 4. 常数比 \(t^2\) 更大

此时 \(\mathcal M=O(1/q,1/t)\)，故 \(F,g,j,P',N\) 全趋零。若 \(\omega=\tau\)，从 37 量扣去这五个独立限制尚有 32 量，必须再降两维。若 \(\tau=o(\omega)\)，由第 3 节知 \(\lambda\ne0\)，且只需再降一维即可。下面以 \(\mathbf D=(K,\lambda,H)\) 记三列首项。

**\(H\) 为单位。** 此时 \(\alpha=O(1/(qt))\)，(1) 成为
\[
 \mathcal B\mathcal M=-\mathcal U+O(1/(qt)).
\]
由 (4) 推出 \(\bar{\mathcal U}\) 与 \(\bar{\mathbf D}\) 共线。确实，若 \(\bar{\mathcal U}=0\) 即成。否则 \(\mathcal B^{-1}=O(1/q,1/t)\)，乘上 \(2q/\mathcal B\) 后误差仍趋零。代入 (4) 得
\[
       \mathbf D=(q/t-2q/\mathcal B)\mathcal U+o(1).
\]
因 \(\mathcal U\) 有单位分量，括号整，结论成立。若 \(\omega=\tau\)，共线性给两条独立限制。若 \(\tau=o(\omega)\)，由 \(\lambda\ne0\) 和 \(g\to0\)，第 3 节已知 \(P_5/\omega\) 不含 \(P_6\)，共线性使 \(P_6\) 唯一，足够。

**\(H\to0\)。** 若 \(\tau=o(\omega)\)，则 \(H=-5K\) 在剩余域成立，足以降维。若 \(\omega=\tau\)，则 \(H=0\) 已给一个新限制，且 \(K,\lambda\) 均为单位。还须证明一条限制。由 (2) 的第七组合得
\[
                         qN=o(1),\qquad N=\alpha j.
\]

* 若 \(|q/t|\ge1\) 且 \(|\alpha q/t|\ge1\)，则 \(tj\to0\)。由 (4) 第三行乘 \(t/q\)，得 \(\bar{\mathcal U}_3=0\)。
* 若 \(\alpha\to0,\ \alpha q/t\to0\)，则 (1) 给 \(\mathcal B\mathcal M=-\mathcal U+O(\alpha)\)。如上在 \(\bar{\mathcal U}\ne0\) 时将误差乘以 \(2q/\mathcal B\)，所得为 \(O(\alpha,\alpha q/t)=o(1)\)，仍得共线性。
* 剩下只能 \(|q/t|<1,\ |\alpha|\ge1\)。此时 \(2q\mathcal M\to\bar{\mathbf D}\) 的意义是两者差入极大理想。若 \(\alpha\) 有极点，(1) 除以 \(\alpha^3\) 后，第一行保证 \(\mathcal B/(q\alpha^3)\) 整。但 \((K,\lambda,0)\) 和 \((K,\lambda,2K\lambda)\) 在剩余域不成比例，矛盾。若 \(\alpha\) 为单位，第一行使 \(\mathcal B/q\) 整。其余高量固定后由 \(\bar\alpha,\overline{\mathcal B/q}\) 两个量就可回读 \(\mathcal U\) 的三个分量，故至少减一维。

已穷尽常数极点任意深度。

## 5. 剩余形状的精确范围

现在 \(q\to0\)。由 (2)、(3) 得
\[
 K=3X,\qquad \lambda=3Z,\qquad XZ=0,\qquad H=0
\]
在剩余域成立。故 \(24H-15K\lambda=0\)，必须 \(\tau=o(\omega)\)。若 \(K\ne0\)，则 \(X\ne0,\ Z=\lambda=0\)。由十行除以 \(t^2\) 得 \(c/t\) 整，九行给 \(g=0\)。第七组合给 \(P'=j\)，由 \(b=l_0=0\) 和 \(Y_{25},Y_{23}\) 又有 \(P'=-2j\)，从而无非零方向。故 \(K=0\)，由 \(Y_{30}=8k+3K,\ D_{*,10}=A+k\) 得所述十次槽。

因而剩余只有 \(\lambda\ne0\) 或 \(\lambda=0,g\ne0\) 两类。后者若 \(g=0\) 则仍有 \(P'=j=-2j\)，导致同一矛盾。前者归一 \(b=-2,l_0=3\) 后有 \(Z=-8/3,\ s,c/t\) 整（分别由十一和九行），\(F=0,P'=j\)。若 \(\alpha\) 整，则 \(P'=j=N=0\)，由第 3 节的奇层计数矛盾。若 \(\alpha\) 有极点也有 \(j=P'=0\)，但此时不能直接令 \(N=0\)。

**核验范围。** 此页使用[独立位移的投影脚本](reflection_free_wide.py)、[商列脚本](reflection_free_tail.py)及[完整奇高行](reflection_free_finite.py)。Lean 核验第 2 节的代数收口。阶界、超越次数和区域覆盖均为书面证明。
