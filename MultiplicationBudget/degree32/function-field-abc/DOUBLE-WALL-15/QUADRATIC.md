# 纯二次半差也给出整张水平面

接[半差补充 §§4–5](HALF-DIFFERENCE.md)。取一般 \(\Xi\)，特别 \(y\tau\ne0\)。若 M 有界而半差无界的方向为 \([X^2]\)，则相应标签水平，且在整张 \(Y_8\) 不变的水平面上均可由同标同方向实现。纯一次的独立论证见[一次方向](LINEAR.md)。

## 1　记号和原方程

假定前页的平移还不能补齐整面。沿子列用
\[
 h=N_2,\quad m=N_4,\quad N_1=c m,\quad w=N_3,\quad v=N_5,\quad k=N_6,\quad
 G=qg=N_7,\quad j=N_8,\quad F=qf=N_9,\quad D=qd=N_{10}.
\]
本页 D 是标量，八次旗写 \(D_0\)。前页给 \(|h|\gg|m|\to\infty,\ c=O(1)\)，其余系数均为 \(o(|m|)\)。这里 \(\gg\) 表示左边与右边之比趋于无穷。仍有 \(q=N_{12}\)，\(C=N^2-M^2+Y=rT+sD_0\bmod E\)。沿列允许所有目标槽移动，可逐项作任意小一般扰动使 \(qr\ne0\)。以下按需要取子列，使有限多个比值在扩充实线上有极限。

置
\[
 \alpha=m/h,\quad \beta=k/m,\quad U=qh,\quad V=Dm,\quad R=r/2,\quad t=R/U .
\]
由 \(C_{20},C_{18},C_{17},C_{16},C_{15},C_{14},C_{13},C_{11}=0\) 得下列每个式子为 \(O(1)\)。
\[
\begin{array}{c|l}
20&qj+D^2/2\\
18&qk+Dj+F^2/2\\
17&qv+DG+Fj\\
16&U\alpha+Dk+FG+j^2/2\\
15&qw+Dv+Fk+jG\\
14&U+V+jk+Fv+G^2/2\\
13&Uc\alpha+Dw+Fm+jv+Gk\\
11&cV+Fh+jw+Gm+kv .
\end{array}                                                     \tag{1}
\]
若 15 行及 17 以上每行的平方系数均趋零，便有 \(M-S\) 的极限至多常数，继而 \(\tau=0\)，矛盾。检验 17 以上还要计入 \(q^2,qD,qF\)，下文使用此矛盾处都会有这三项趋零。

另由 \(C_{12}, C_{10}, C_9, C_7\) 为 \(r, rd, rf, rg\)，有
\[
\begin{aligned}
 tq&=D+\alpha j+(k^2/2+Fw+Gv)/h+O(1/|h|),\\
 tD&=j+\alpha k+c\alpha F+(Gw+v^2/2)/h+O(1/|h|),\\
 tF&=G+\alpha(cj+v+\beta w)+O(1/|h|),\\
 tG&=v+\alpha(ck+w)+O(1/|h|).
\end{aligned}                                                     \tag{2}
\]
右边乘 h 也分别等于 \(R,Rd,Rf,Rg\)，含相同的误差。

## 2　六次系数必须占第三个量级

令 \(B=\max_{i\ge5}|N_i|\)。有 \(w=O(B)\)，否则将 N 扣去 E 再归一便得 \(X^3\in W\)，可用 \(X^2X^3\) 补五次。又 B 有正下界，否则 (1) 的 14 行给 \(q=O(B|\alpha|+1/|h|)\)，15 和 17 以上各行均趋零。

由 14、11 行得 \(q,F=o(B)\)。若 \(|D|\asymp B\)，则 \(R\sim Dh\)，而 \(Rd=O(B|h|)\)，与 \(D=qd\) 矛盾。故 \(D=o(B)\)。如 \(|j|\asymp B\)，则 \(Rd\sim jh,\ R=o(B|h|)\)，由 \(Rg=O(B|h|)\) 知 \(|d|\to\infty,\ g/d=O(1)\)，故 \(f=O(1)\)，\(G=o(B)\)。B 有界时这已使 15 和 17 以上各行趋零。若 B 无界，则 16、14 行依次给
\[
 qm\sim-j^2/2,\quad Dm\sim-qh,\quad
 R=(q/D)(Rd)\sim-jm .
\]
故 \(|jh|=o(m^2)\)（用 \(D=o(B)\)），\(d\sim-h/m\)，且 \(|qh|+1+|d|=o(|r|)\)，可按前页 §4 第 1 项补齐，矛盾。

因此 \(j=o(B)\)。若 \(|G|\asymp B\)，则 \(Rf\sim Gh,\ R=o(B|h|),\ Rg=O(B|h|)\)，故 \(G=O(F)\)，矛盾。于是所有七次以上系数均为 \(o(B)\)，B 必趋无穷，否则再次违反 \(\tau\ne0\)。若 \(|v|\asymp B\)，则 N 模 E 除 B 的极限可补五次。故
\[
 |k|\to\infty,\qquad q,D,F,G,j,v=o(|k|),\qquad w/k-c\to0 .           \tag{3}
\]
最后一式因为 W 同时含 \(X^6+\lim(c) X^3\) 和 \(X^6+\lim(w/k) X^3\)，用 \(C/(2hm)\) 和 N 模 E 除 k 即得。

## 3　再取一次旗空间中的线性组合

置带号量 \(S_*= \alpha k,\ T_*=\beta k,\ L=1+|j|+|S_*|\)。这里的 \(S_*,T_*\) 与平方根及十二次旗无关。由 (2) 后三行
\[
\begin{aligned}
 tD&=j+S_*+o(|S_*|)+O(1/|h|),\\
 tF&=G+\alpha(cj+v+\beta w)+O(1/|h|),\\
 tG&=v+\alpha(ck+w)+O(1/|h|).
\end{aligned}                                                     \tag{4}
\]
若 \(|t|\to\infty\)，则
\[
                         v=O(L+|T_*|).                            \tag{5}
\]
否则 (4) 和 (2) 首行给 \(q,D,F,G=o(|v|)\)。在旗空间模 E 看
\(N-(k/C_6)C\)。其六次精确为零，因 \(C_6\sim2hm\)，由 (4) 知七次以上除八次外均为 \(o(|v|)\)。八次也如此，因为 \(C_8=2kh+m^2+2Gcm+2vw+O(1)\)，而 \(j=o(|v|)\)。五次为 \(v+o(|v|)\)，用 \(C_5=2wh+2c m^2+O(1)\)。归一即得 \(W\) 中仅含五、三次的非零向量，可由自身或乘 \(X^2\) 补五次。

前页 §4 第 2 项的分母为 \(2(U+R\alpha)\)。把 \(N_4=m\) 以外的一次系数也计入其误差，未能补面便有
\[
       U+R\alpha=O(1)+o(|U|).
\]
这里需稍加精确。\(N_1\) 的一次增量与原一次、三次系数的交叉项均在 E 内，与四次的交叉项已计入分母。因此该项证明中剩余的误差只需
\(O(1+|q m|+|R|B/|h|)\)，由 (3) 得 \(O(1)+o(|U|+|R\alpha|)\)。移项即得上式。故只余两类
\[
 \text{I}\quad |U|\to\infty,\ t\alpha\to-1,\qquad
 \text{II}\quad U=O(1),\ R\alpha=O(1).
\]
此处三次增量和一次增量均必须趋零。若分母压过上述误差且 \(|R|/|h|\) 未趋零，也已由 \(B\to\infty\) 控住一次增量。两增量的乘积落在 E。

## 4　第一类

此时 \(|R|\gg|U|\)。未能用前页 §4 第 1 项补面，必有 \(|R|=O(|d|)\)，故 \(U^2=O(|V|)\)，用 \(V=U\alpha d\) 即可。由 (4)、(5) 得
\[
 D=-\alpha(j+S_*)+o(|\alpha| L),\quad
 G=O(|\alpha|(L+|T_*|)),\quad F=O(\alpha^2(L+|T_*|)).
\]
因 \(|\alpha T_*|=|\beta S_*|\)，有 \(G=o(L),\ F=o(|\alpha| L)\)。14 行给 \(V=O(L|k|)\) 且 \(V+jk=o(L|k|)\)。若 L 有界，直接见 \(qk=O(\sqrt{|k|}|\alpha\beta|)\to0,\ Dv,Fk,jG\to0\)，违反 \(\tau\ne0\)。

故可设 \(L\to\infty\)。16 行中 \(\alpha U=o(L)\)，于是
\[
                  j^2/2-S_*j-S_*^2=o(L^2).
\]
有 \(j/S_*\to J=1\pm\sqrt3\)。结合 \(V+jk=o(L|k|)\) 得 \(\beta/\alpha\to(J+1)/J\)。另一方面 (2) 首行乘 m 给
\[
 R\alpha=V+\alpha m j+S_* k/2+o(|S_* k|).
\]
左边为 \(O(|U|)=o(|S_* k|)\)，代入 D 的表达式反得 \(\beta/\alpha\to2\)，矛盾。


## 5　第二类的有界 t

以下恒有 \(q=O(1/|h|)\)。对任意 t，(2) 首行和 11、13 行给
\[
\begin{aligned}
 D&=-\alpha j-\beta S_*/2+o(|\beta S_*|)+O(1/|m|),\\
 F&=-\alpha(G+cD+\beta(v+jw/k))+O(1/|h|),\\
 F&=-\beta(G+(w/k)D+jv/k)+O(1/|m|).
\end{aligned}                                                     \tag{6}
\]
若 t 有界，首行误差中的 \(O(1/|m|)\) 可改成 \(O(1/|h|)\)。用 (4) 首行得
\[
   j\sim-S_*,\quad D=\alpha S_*-\beta S_*/2+
        o((|\alpha|+|\beta|)|S_*|)+O(1/|h|).
\]
由 (4) 后两行及 (6) 第二行有
\[
 v=O(|S_*|),\quad F,G=O((|\alpha|+|\beta|)|S_*|+1/|h|).
\]
确实先用 \(v=O(|G|+|S_*|)\)，代回 \(G=O(|F|+|\alpha v|+(|\alpha|+|\beta|)|S_*|+1/|h|)\)，再用 F 式吸收即可。

若 \(S_*\) 有界，则 \(F k\to0\) 由 (6) 第二行直接得，15 及 17 以上各行趋零。若 \(|S_*|\to\infty\)，则 14 行除 \(S_* k\) 得 \(\alpha/\beta-3/2=o(1+|\alpha/\beta|)\)，16 行除 \(S_*^2\) 得 \(3/2-\beta/(2\alpha)\to0\)，矛盾。

## 6　第二类的无界 t

可取 \(|t|\to\infty\)。由 (4)–(6) 得
\[
 G=o(L+|T_*|),\quad F=O(|\alpha|(L+|T_*|)),\qquad
 j^2/2-S_*j-S_*T_*/2=O(1)+o(L^2+|S_*T_*|).                       \tag{7}
\]
末式用 16 行，其中 \(|\alpha| T_*^2=|\beta S_*T_*|\)。

### \(|\beta|\gg|\alpha|\)

若 \(|j|\to\infty\)，由 (7) 得 \(j^2\sim S_*T_*,\ |S_*|\ll|j|\ll|T_*|\)，此处 \(\ll\) 为小 o。由 (6) 得 \(D=O(j^2/|k|)\)，故 (4) 给 \(1/t=O(|j/k|),\ G=O(|j T_*/k|)=o(|j|)\)。又 \(|F|=O(|\alpha T_*|)=O(j^2/|k|)\)。代 14 行，\(V=O(j^2/|\beta|)=o(|jk|)\)，其它项除 jk 亦为零极限，矛盾。

故 j 有界，\(S_* T_*\) 有界，\(S_*\to0\)。由 (6) 得 \(D=O(1/|k|)\)，将两条 F 式相等除以 \(\beta\)，得
\[
 G=O(1/|k|+|jv/k|+|\alpha|(|j|+|v|))=o(1).
\]
于是 \(D v,Fk,jG\to0\)，再次违反 \(\tau\ne0\)。

### \(|\beta|=O(|\alpha|)\)

有 \(j,v=O(1+|S_*|)\)，\(D,F=O(|\alpha|L+1/|m|)\)，\(G=o(L)\)。若 \(S_*\) 有界，(6) 第二行给 \(F k\to0\)，其余同上。故 \(|S_*|\to\infty\)，设 \(\beta/\alpha\to\mu,\ j/S_*\to J\)。将 14 行乘 \(\beta/S_*^2\)，16 行除 \(S_*^2\) 得
\[
                     J(\mu-1)=\mu/2,\qquad J^2-2J-\mu=0.
\]
只有 \((\mu,J)=(0,0),(5/4,5/2)\)。这两组均有 \(J+1\ne0\)，所以
\(Rd\sim h S_*(J+1)\)，\(|d|\to\infty\)，且 \(Rg=O(|h S_*|)\)。因此 \(f=O(1),\ F=O(1/|h|),\ G=O(|D|)\)。20 行还给 D 有界。

第一组由 14 行得 \(V=-jk+O(1)\)。代 16 行得
\[
                       j^2/2-j T_*=O(1).
\]
若 \(|T_*|\to\infty\)，则 \(j=O(|T_*|)\)，把 \(D=-\beta j+O(1/|m|)\) 与 (6) 首行比较得 \(j/T_*\to-1/2\)，矛盾。故 \(T_*,j\) 有界，\(D=O(|\beta|)\)。此时 \(Dv=O(|\beta S_*|)\to0,\ G\to0\)，仍违反 \(\tau\ne0\)。

## 7　末组常数和原旗

取 \((\mu,J)=(5/4,5/2)\)，有
\[
 D/(\alpha S_*)\to\delta=-J-\mu/2=-25/8,\qquad
 (1/t)/\alpha\to\delta/(J+1)=-25/28 .
\]
抽子列令 \(c\to c_0,\ v/S_*\to e,\ G/(\alpha S_*)\to l\)。将 13 行除 \(S_*^2\)，11 行乘 \(\beta/S_*^2\)，再将 (4) 第二行除 \(\alpha S_*\)，分别得
\[
  \delta c_0+l+Je=0,\quad
  \delta c_0+l+\mu(e+Jc_0)=0,\quad
  l+Jc_0+e+\mu c_0=0.
\]
最后一式左边原有 \(tF/(\alpha S_*)\)，它是 \(O(1/S_*^2)\)，用 \(F=O(1/|h|),\ \beta\asymp\alpha\)。前二式给 \(e=5c_0/2\)，代第三式和第一式得 \(c_0=e=l=0\)。由 \(G/D=g/d\to0\) 得 \(f\to y/2\ne0\)。

此处不能从 15 行推出 \(\tau=0\)，因为 18 行的 Dj 未必趋零。改用两次恢复同一旗。首先
\[
                N-(q/r) C = \big(j-C_8/(2ht)\big)D_0 \bmod E.
\]
由于 \(C_8/(2h)=k(1+1/(2\mu)+o(1))\)，右边系数除 \(S_*\) 趋于
\(J+(25/28)(1+1/(2\mu))=15/4\)。又 \(C_6\sim2hm,\ C_5=o(|hk|)\)。故
\[
                        A=O(1/|\alpha|),\qquad B_0=o(1),
\]
其中 \(A,B_0\) 是 \(D_0\) 的六、五次系数。

再用[半差补充 §3](HALF-DIFFERENCE.md) 的 \(H,D',\Delta\) 和 \(N_{6,5,3}\) 向量式。这里 \(|\alpha d|\to\infty\)，由 \(R\alpha=O(1),\ Rd\sim h S_*(J+1)\) 及 \(|h|\alpha^2\asymp |k|\) 的绝对量级得到。因 \(g=o(|d|),\ a=x-d\)，有
\[
 H_6\sim-d^3,\quad H_5\sim-fd^2,\quad D'_6\sim2d,\quad D'_5=2f-y=o(1).
\]
所以 \(\Delta_6\sim-2d,\ \Delta_5=o(1)\)。另一方面
\[
 k-qH_6-jD'_6\sim Dd^2,\qquad
 v-qH_5-jD'_5\sim fDd.
\]
这里 \(k=S_*/\alpha,\ D\sim\delta\alpha S_*,\ j=O(|S_*|)\)，故均是严格主项。两式之比给 \(d\Delta_5/\Delta_6\to y/2\)，与前述极限零矛盾。至此二次方向全部处理完毕。
