# 严格主导区的大四次位移与平方根求和相消

沿[实位移上界](a-strict-axes.md)的一般实 \(R_3\) 铅笔。这里处理两种严格主导下
\[
      |\ell|>\max(|K|,|K|^{3/2}),\qquad |\ell|\ge |R_{15}^{\rm phys}|.
\]
在此范围构造 **六个九阶、两个十二阶、九个二阶** 无序极点，穷尽全部实可提升中心。令原标签
\[
 j=\bar S_{11}-3\bar S_{13}\bar S_{14}/4,\quad S=\bar S_{13},\quad
 \tau=\bar R_{15},\quad y=\bar R_{14}/\tau .
\]
用[148 点页](a-positive-ends.md)的 \(f=h_9,g=h_{10}\)，即对
\[
 \sqrt{v^{16}\bar S(1/v)-w\,v^{16}\bar R(1/v)/\tau}
\]
取常数项为一的展开。置 \(A=-2f(0)\)。冻结标签一般，所以 \(j,S,\tau,A,y\) 均非零，\(f\) 有九个互异非零复根，且 \(g\) 在其上无零点。后两点也由 \(\bar S_7,\bar S_6\) 的独立常数主元得到。

| 区域 | 实可提升原像的端点 | 对 \(I_A\) 的贡献 |
|---|---|---|
| 两个三次代数 | 与 \(j\) 同号 | 各 \(+1\) |
| 两个十二阶极点 | 与 \(j\) 反号 | 各 \(+1\) |
| 九个二阶极点 | 实根 \(f(w)=0,\ w/\tau>0\) 在 \(-\operatorname{sgn}(\tau g(w))\) 端 | 每根 \(2\operatorname{sgn} f'(w)\) |

最后一组单独给出[148 点页式 (1)](a-positive-ends.md)的求和项。因此两批合并时，两端差只留下端点符号。下文各代数运算见[复算程序](a_strict_quartic.py)。

## 1. 公共图与三次代数

使用[一次主导](a-linear-quartic.md)、[二次主导](a-quadratic-quartic.md)的振幅 \(\alpha=\ell\)，\(L=1\)，\(U,W,G\) 归一。设
\[
 \epsilon=K/\ell,\quad\delta=K^3/\ell^2,\quad
 r=\rho^{17}\tau/\ell,\quad\delta r=\rho^{17}\tau\epsilon^3,\qquad J=\rho^5j.
\]
\(\epsilon,\delta\to0\)，且 \(U,W,r\) 有限。记
\[
 F_5=\{(2G-2-\delta)E_5-[2G(G+1)-\delta(G-4)/2](pE_2-qE_1)\}/\epsilon .
\]
这是旧页的多项式。末行始终指去掉 \(R_3\) 后的行，恢复它只需加
\(2V\epsilon^3 r \rho^{12}R_3/\tau\)。下表中 \(m\) 是较小侧标签，\(V\) 是大行的位移，\(Y\) 为另一位移。

| 主导 | \(V,Y,m,\sigma\) | 大、小、末行 | \(h,e,S_*\) |
|---|---|---|---|
| 一次 | \(W,U,p,1\) | 2,1,7 | \(3,5,1\) |
| 二次 | \(U,W,q,\rho^3 S\) | 1,2,6 | \(2,2,S\) |

前两页第 1 节排除 \(G\) 极点、证明 \(x=\operatorname{res}G\ne1,\ V\to2/(x-1)\) 及
\[
     Y,r=O(M),\qquad M=\max(|m|,|J|,|\epsilon\sigma|)
\]
时未用末行，亦未用奇阶。取 \(m,J,\epsilon\sigma\) 除最大尺度的非零向量，先由小行、0 行解 \(Y,r\)，代入第 3、4、5、末行，所得线性式记 \(B_i\)。**不使用末行降秩**。前三条对该向量的行列式为
\[
  (16\text{ 或 }4)\, x^4(2x+1)N(x)/(x-1)^5,\qquad N(x)=3x^3-9x^2-x-1 .
\]
\(x=-1/2\) 排除仍成立。一次图由 \(F_5\) 直接排除，二次图由第 5、3 行得 \(\epsilon\sigma=o(M),\ m\sim3J\)，继而 \(F_5/\sigma\to25/9\)。

设 \(N(x)=0\)。程序在 \(\mathbb Q[x]/N\) 检验第 3、4 行对第一、三列的主元非零，故取
\[
 (Y,r,m,\epsilon\sigma)=J(Y',D,Q,Z).
\]
消掉大行、小行、0 行后，\(B_3,B_4,B_5\) 对 \(Q,Z,x\) 的 Jacobian \(\Delta\) 是单位，\(Y',D,Q,Z,V\) 和末行 \(v_*=B_{\rm last}\) 也是单位。两图的 \(Q,V,Y',D,v_*\) 相同，二次图的 \(Z,\Delta\) 为一次图的 \(-4,1/4\) 倍。\(N\) 唯一实根处按 \(Q,Z,V,Y',D,v_*,\Delta\) 顺序的符号为
\[
      (+,\pm,+,-,+,-,-)
\]
其中一次图取正，二次图取负。以有理区间判定，未用浮点近似。

取 \(t=\rho^h\)。大行保持，余行各除 \(J\)，用 \(\delta=\rho^{17}\tau\epsilon^3/r\)。有
\[
 K_0=t^3 Z\tau/(S_* D),\qquad
 t^9 R_3\longrightarrow -v_* \tau S_*^3/(2 V Z^3 j^3 D).
\]
因此各根唯一提升，实根只有一个端点的有序提升，即 \(R_3\) 与 \(j\) 同号时。求定向时用列 \(V,Y',D,Q,Z,G,\rho\)，按大、小、0、3、4、5、末行排序。三个主元积为 \(4(x-1)^2\)。按[原定向](a-orientation.md)，把源换元行列式、行乘数及原分母合乘，得
\[
 \frac{j^{16}V Z^{12}D^6\rho^{39h-1}}{\tau^7}
 \begin{cases}-3/4&\text{一次},\\1/(2S^{13})&\text{二次}.\end{cases}
\]
分子首项为 \(4(x-1)^2\Delta(-9hv_*/\rho)\)，故 \(K_0>0\) 时符号均为正。

## 2. \(G\to0\) 时的两个十二阶极点

### 2.1 一次主导

用[一次页 §§2–3](a-linear-quartic.md)的四主元 \(E_0,E_1,E_2,F_5\) 解 \(U,W,r,G\)。此处保持 \(\delta\) 独立，另加约束
\(r-\rho^{17}\tau\epsilon^3/\delta=0\)。记 \(D_*=\max(|\rho|,|\epsilon p|),\ N_*=|\epsilon|D_*^9\)。旧页的精确展开给
\[
\begin{aligned}
 r&=J-p+o(M),\\
 E_3&=C+\delta(\epsilon-p-J)+o(N_*,\delta M),\\
 E_4&=\delta(-9\epsilon+15p/4-3J/4)+o(N_*,\delta M),\\
 E_7&=\delta(-8\epsilon+4p-4J)+o(N_*,\delta M)
\end{aligned}
\]
其中 \(C=\epsilon\rho^9[-2f(-\epsilon p/\rho)]\)，由本页程序逐项比对。若 \(|\delta| M\ge N_*\)，由 \(\delta r=\rho^{17}\tau\epsilon^3\) 得 \(r=o(M)\)。故第 4 行迫 \(p\sim J,\epsilon\sim J/3\)，于是 \(D_*=|\rho|\)。由第 3 行必 \(|\delta|\asymp|\rho|^9\)。

取 \(p=\rho^5 Q,\ \epsilon=\rho^5 Z,\ \delta=\rho^9 d\)。额外约束除 \(\rho^5\)，三余式各除 \(\rho^{14}\)。前三式为
\[
          j-Q,\quad ZA+d(Z-Q-j),\quad d(-9Z+15Q/4-3j/4).
\]
给 \(Q=j,\ Z=j/3,\ d=A/5\)，主元 \(3Aj\)。末行加上 \(R_3\) 后的首式为 \(v_*-4 Z^6 t^{12}R_3/d\)，
\(v_*=d(-8Z+4Q-4j)\)。此时 \(U/\rho^5\to j/6\) 非零。得到
\[
  K_0\sim 9A/(5j^2t^3),\qquad t^{12}R_3\longrightarrow -486A^2/(25j^5).
\]
若 \(|\delta| M<N_*\)，则 \(C=o(N_*)\)。由两端系数非零，必 \(|\epsilon p|=|\rho|\)，见 §4。

### 2.2 二次主导

先取 \(|q|\le|\rho|^3\)。用[二次页 §§2–3](a-quadratic-quartic.md)的 \(E_0,E_1,E_2\) 解 \(U,W,r\)。记 \(T=G+\epsilon(1-\epsilon)(4S_{12}-S_{14}^2)/8\)，此处 \(S_i\) 取物理值。若 \(|q|=|\rho|^3\)，旧页仅用第 3、4 行与 \(\delta r\) 即得矛盾。否则 \(M=o(|\sigma|)\)。设 \(N_*=\max(|\epsilon\rho^9|,|T|M,|\delta|M)\)，旧页的权表给
\[
 \begin{aligned}
 r&=J-q+o(M),\qquad (T+\delta)M=o(N_*),\\
 E_3&=\epsilon\rho^9 A+T(J-q)+\delta(-2q-\epsilon\sigma/4)+o(N_*),\\
 E_4&=T(J-q-\epsilon\sigma)+\delta(11q/4+J/4+5\epsilon\sigma/4)+o(N_*).
 \end{aligned}
\]
第二条估计用 \(F_5\)。这里 \(A\) 与一次图相同，已在脚本以 \(S_{11}=J+3S_{13}S_{14}/4\) 换元后核对。若 \(|\delta|M<N_*\)，则 \(T M=o(N_*)\)，第 3 行矛盾。故 \(|\delta|M=N_*\)，\(r=o(M),\ T\sim-\delta\)。第 4 行给 \(3J+9\epsilon\sigma/4=o(M)\)，故 \(q\sim J,\ \epsilon\sigma\sim-4J/3\)。第 3 行遂给 \(|\delta|\asymp|\rho|^6\)。

取 \(q=\rho^5Q,\ \epsilon=\rho^2 Z/S,\ T=\rho^6 B,\ \delta=\rho^6 d\)。用额外约束、第 3、4 行、\(F_5\)，分别除 \(\rho^{5,11,11,9}\)。首式为
\[
 \begin{aligned}
 &j-Q,\quad AZ/S+B(j-Q)+d(-2Q-Z/4),\\
 &B(j-Q-Z)+d(11Q/4+j/4+5Z/4),\qquad -4(B+d)S .
 \end{aligned}
\]
解为 \(Q=j,\ Z=-4j/3,\ d=-4A/(5S),\ B=-d\)，列 \(B,Q,Z,d\) 的主元 \(12Aj\)。\(W/\rho^5\to j/6\)。末行除 \(\rho^{11}\)，首式为 \(v_*-4(Z/S)^6 t^{12} R_3/d\)，其中 \(v_*=-2BZ+4d(Q-j)\)。因此
\[
    K_0\sim-9AS/(20j^2 t^3),\qquad
    t^{12}R_3\longrightarrow-243 A^2 S^4/(3200j^5).
\]

### 2.3 两个符号

两处都只有一侧 \(K_0>0\)。先将 \(r\) 放为独立源变量，约束加在最后一行，消去它时主元为 1。一次列 \(U,W,r,G,Q,Z,d,\rho\)，二次列 \(U,W,r,B,Q,Z,d,\rho\)。行按先前主元、额外约束、其余各行的顺序。一次主元 \(-64\)，二次主元 4。换用 \(F_5\) 引入 \((2G-2-\delta)/\epsilon\) 倍数，其余行变换保留排列符号。源坐标末尾另加独立的 \(r\)，此列在新坐标序中排第三，故沿第八行展开的符号为 \((-1)^{8+3}=-1\)。程序直接计算整个八阶行列式。源换元行列式、行乘数与原分母合乘，首项各为
\[
 3W Z^{32}\rho^{215}/(2d^8),\qquad U Z^{32}\rho^{143}/(S^{33}d^8).
\]
分子用两组主元乘 \(-12h v_*/\rho\)。代回均为正号，余下的 \(\rho\) 次数为 \(-216,-144\)。故各给 \(+1\)。

## 3. 二次图大 \(q\) 的排除

若 \(|q|>|\rho|^3\)，\(G\to0\)，由[二次页 §4](a-quadratic-quartic.md)用前四行解主元，把除大行外的各行除 \(q\)，记为带帽行。取 \(q=d^3,\rho=ds\)。该页对 \(\widehat E_4\) 的两次展开并未使用末行，故仍得 \(z=\rho/(\epsilon q)\) 是单位。在此不能沿用其第 5 节含末行的组合式。改取
\[
     P=\widehat E_4,\qquad
     D=(1-2\epsilon)\widehat E_5-\epsilon(4+q^2/8)\widehat E_4 .
\]
在 \(\delta=0\) 时，旧页使用的两个代换是 \(s=d^2t\) 和 \(t=\epsilon z\)。分别先视 \(\epsilon\) 或 \(q\) 为参数作展开。第一种证明 \(D\) 的 \(q\) 次数至少 10，第二种证明 \(\epsilon\) 次数至少 12。在公共角点，
\[
     P/(\epsilon^{10}q^8),\quad D/(\epsilon^{12}q^{10})
\]
的剩余对 \(\bar S_7,\bar S_6\) 的主元依次为 \(z^9,z^{10}\)，前者不含 \(\bar S_6\)。两展开为同一形式解的重排，由 \(d^i s^k\mapsto q^{(i+2k)/3} \epsilon^k z^k\) 看出无负幂，故可同时取界。恢复 \(\delta\) 带来 \(O(\delta)\)，因 \(r\sim-q,\ \delta=O(\epsilon^{20}q^{16})\) 无影响。第一个剩余迫 \(z\) 对其它标签代数，第二个遂违反 \(\bar S_6\) 的独立性。故无此种中心。

## 4. 一次图的九个二阶极点

设 \(|\epsilon p|=|\rho|\)，则 \(p\gg\rho\) 按范数比较，且 \(r\sim-p\)。令 \(z=\rho/(\epsilon p),\ w=-1/z,\ P(z)=-2f(w)\)，
\[
                        B(z)=4g(w)+w P(z).
\]
有 \(\delta=O(\epsilon^{20}p^{16})\)。以 §2.1 同一四主元消去，得到
\[
\begin{aligned}
 E_3 &=\epsilon\rho^9(P(z)+o(1)),\\
 E_4 &=\epsilon\rho^{10}\big[(\epsilon-p/4)B(z)+o(\epsilon,p)\big].
\end{aligned}
\]
给出第二行所需的细节。令 \(\delta=0\)，在隐式解的单项 \(\epsilon^i p^a\rho^b\) 上以 \((i+b,a+b)\) 计次。[一次页 §2](a-linear-quartic.md)的两次展开给第 4、7 行下界 \((11,10)\)。本页程序将 \(a+b\) 推进到 12，保留 \(\epsilon\) 为参数。两行的 \((11,10)\) 都消失；\((12,10)\) 依次为 \(\epsilon^2\rho^{10} B,\,2\epsilon^2\rho^{10} B\)；\((11,11)\) 依次为 \(-p\epsilon\rho^{10}B/4,0\)。程序用平方根递推直接比对这几个多项式。其它项代 \(\rho=\epsilon pz\) 后均严格较小。恢复 \(\delta\) 对三余式的影响更小。

所以 \(P(z)=0\) 于剩余，\(B(z)\ne0\)，且 \(\epsilon/p\to1/4\)。暂以 \(t=p,\ k=\epsilon/p,\ \rho=zkt^2\)。以 \(r\) 为源变量时 \(\delta=\rho^{17}\tau\epsilon^3/r\)，先改 \(r=tD\) 则各行正则，解主元后 \(D\to-1\)。这与先保持 \(\delta\) 独立再增补约束等价。第 3、4、7 行除以 \(t^{19,22,22}\)，得到
\[
 k^{10}z^9P(z),\quad k^{12}z^{10}(1-1/(4k))B(z),\quad
 2k^{12}z^{10}B(z)+4k^{15}z^{12}t^6 R_3/\tau .
\]
首两行依次以 \(z,k\) 作主元，最后一行给
\[
  t^6R_3\longrightarrow -\tau B(z)/(2k^3 z^2),\qquad
  K_0\sim-k^{10} t^{18}\tau z^9 .
\]
\(U/t\to1/4,\ W\to-2\)。在 \(t\mapsto\zeta t,\ \zeta^3=1\) 下，\(\rho\mapsto\zeta^2\rho\)，\(p,U,\epsilon,r\) 同乘 \(\zeta\)，\(W,G,z,k\) 不变。物理权和提升唯一性保证原解固定。原域中 \(t^3=b_0^{-2}(\bar S_{14}-4a_0)^3\)，\(w=-b_0 K_0(\bar S_{14}-4a_0)/\ell_0\) 也能读回。故局部参数为 \(t^3\)，极阶为二，各中心互异。

列用 \(U,W,r,G,z,k,t\)。用 \(r\) 的主元时可先换成 \(D\)，该列和源行列式的额外 \(t\) 相消。源、行与原分母合乘的首项为
\[
       -3W r^6 k^{48} t^{23} z^{36}/(2\tau^7).
\]
分子用 \(-64\)、首两行的主元和末行的 \(-6v_*/t\)，其中 \(v_*=2k^{12}z^{10}B\)。比值的符号为 \(\operatorname{sgn}(z\tau P'(z))\)。有序实提升恰要求 \(z\tau<0\)，此时符号化为 \(\operatorname{sgn} f'(w)\)，两支相同。

## 5. 计数与剩余问题

前三个图的 \(t=\rho^h\) 是原域的 \(1/b_0\) 或 \(1/a_0\)。在一次图 \(U,p,J,r,\epsilon\) 的物理权模 3 均为 2，\(W,G,\delta\) 为 0；二次图 \(W,q,J,r,\sigma\) 为奇权，\(U,G,\delta,\epsilon\) 为偶权。按这些权及唯一性，恢复的原量均下降到 \(t\)，特别是负 \(t\) 时二次图也适用。各次恢复均有非零末行斜率，原域守卫 \(K_0u_0w_0\ne0\) 在穿孔域成立。独立冻结标签加发散的 \(R_3\) 给出支配性，其它双有理守卫自动避开。与[以前两批](a-cubic-ends.md)区分也可直接看 \(K_0\) 的阶和 \(a_0,b_0\) 的极阶。以前两批一次主导时 \(1/b_0\) 的阶为一，而这里九点上为二，三次代数上 \(K_0\) 的阶为三，十二阶图上为负三。

由 §4，九点两端贡献之和与差分别为
\[
 \begin{aligned}
 2\!\!\sum_{w/\tau>0,\ f(w)=0}\operatorname{sgn}f'(w)
    &=-1+\operatorname{sgn}(A\tau),\\
 -2\!\!\sum_{w/\tau>0,\ f(w)=0}\operatorname{sgn}(wf'(w)g(w))
    &= F_{\rm rad}+\operatorname{sgn}\tau-\operatorname{sgn}y .
 \end{aligned}
\]
第一式由 \(f\) 首项负、\(f(0)=-A/2\)，在实半轴上加总越零方向得到。第二式由 \(F_{\rm rad}\) 的定义。特别两端差的九根求和在余量中消去。

从[同尺度总式](a-joint-ends.md)扣除 [113 点](a-quadratic-113.md)、[两组 25 点](a-polar-25.md)与本页，记剩余两端的无序有向贡献为 \(C_\pm\)（与电路的 C 类无关）。用 \(H=-4j/3\)，得到
\[
\begin{aligned}
 2I_A={}&23+\operatorname{sgn}(A\tau)-L_{51}-n-e_0+2\chi+J_5+J_6+2G_0+C_++C_-,\\
 C_+-C_-={}&-\operatorname{sgn}(\tau\det M_D)
 +(2-n)\operatorname{sgn}j-2G_1-\operatorname{sgn}\tau+\operatorname{sgn} y .
\end{aligned}
\]
第二式为奇数。符号按[有限形状合计页](a-reciprocal-g.md)定义。由[两条上界](a-strict-axes.md)和已经穷尽的区域，余项只在物理 \(K\to0\)、\(\max(|u|,|w|,|\ell|)\le\max(|K|,|R_{15}^{\rm phys}|)\) 的严格主导两图中，扣除先前 56 和 148 两批。

新有序复次数下界为 \(23576+2(2\cdot3\cdot9+2\cdot12+9\cdot2)=23768\)。两个实端点在以前各自的下界上都至少再加四个有序实解。[Lean](AStrictQuartic.lean)验证两组首式解及计数加法。系列展开、重数、符号和余量公式是计算机辅助经典证明。尚未证明 \(I_A\) 处处非零。
