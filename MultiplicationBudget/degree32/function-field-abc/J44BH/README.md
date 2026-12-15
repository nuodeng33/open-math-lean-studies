# J43/J44　同一 B 标量残差：整条 \(Y_3\) 真逆和共同空靶的六次必要不等式

沿用 [J44BG](../J44BG/README.md)（260cf0dbddc21456d3d634ae68e35810f14a473b）的有序原图、留数和旗。
目标为首一 \(Y=X^{32}+\sum_{5\le i\le30}Y_i X^i+Y_3 X^3\bmod E_{\rm free}\)，
\(E_{\rm free}=\langle1,X,X^2,X^4\rangle\)。
用 \(\mathcal H=Y_{16..30},\ z_m=(Y_7,Y_9,\ldots,Y_{14}),\ y_l=(Y_3,Y_5,Y_6,Y_8),\ y'=(Y_5,Y_6,Y_8)\)；槽向量也表示相应多项式。所有范数取系数欧氏范数，闭包和内部在完整 27 维空间取。

BG 保住了每个一般实 \(\mathcal H\) 上至少两个互异的位移高度，但对给定高度附近的十一低槽只保证逐点宽度。本页给出**不依赖于 \(Y_3\)** 的真逆区域，并把**任意增长速度**的共同缺口限制到一个六次半正定条件。方法是在原方程里同步吸收两种不同的极点，连旧换元失效处也保持同一个实解析标量；不是把几张投影上的解作交。

## 1　结论与适用域

取 BG (1) 的任一横截实旗，要求 BG 的非零 Schur 斜率条件。在此旗的高部小闭邻域上取其解析延拓，所有常数局部一致。BG §5 说明一般 \(\mathcal H\) 的每个实旗都有此性质。量
\[
 R_0=-2\tau\Lambda,\qquad w_0=-1/(2\tau),\qquad
 \rho=Y_{15}-Y_{15}^\star(\mathcal H)=R-R_0,\quad \varepsilon=|\rho|
\]
均按 BG 的中心旗计算，\(\star\) 是 BG (2) 的位移高度。只讨论 \(\varepsilon\) 充分小。记 \(g\ne0\) 为中心斜率，\(\ell_7,L_Z,L_Y\) 是 §3 中只由高部和旗确定的线性型，作用在 \(z_m,z_m,y_l\) 上。

**真逆。** 对任一固定 \(\delta>0\)，存在 \(c>0\)，只要
\[
 0<\varepsilon<c,\qquad
 \varepsilon|\ell_7(z_m)|+\varepsilon^{3/2}\|z_m\|
              +\varepsilon^{5/2}\|y'\|\le c,\qquad
 g^2-4w_0\rho L_Z(z_m)\ge\delta,                                      \tag{1}
\]
则**每个** \(Y_3\in\mathbb R\) 的该完整目标均有真实正则 B 逆。特别地，以
\(\varepsilon(|\ell_7(z_m)|+|L_Z(z_m)|)+\varepsilon^{3/2}\|z_m\|+\varepsilon^{5/2}\|y'\|\le c\)
替代后两条并缩小 c 即可。两中部线性型独立，故此对称版本允许五个中部方向按 \(\varepsilon^{-3/2}\)、另两个按 \(\varepsilon^{-1}\)、三低槽按 \(\varepsilon^{-5/2}\) 增长，\(Y_3\) 完全任意。\(\rho=0\) 时 BG 给的是闭包内部，而非由无界参数读出的真逆。

**排空的必要条件。** 若目标不在 B 实像闭包的内部，特别是处于任一 A/B/C 共同开缺口，则 \(\varepsilon>0\)，且存在与十一低槽无关的局部统一常数 \(C>0\)，使对**一切** \(T\in\mathbb R\)
\[
 \operatorname{sgn}(w_0\rho)
 (w_0\rho+gT+L_Z(z_m)T^2+L_Y(y_l)T^3)
 + C\{\rho^2+T^2+\|z_m\|^2T^4+(1+\|y'\|^2)T^6\}\ \ge0 .                \tag{2}
\]
尤其误差中没有 \(|Y_3|\)。设
\[
 W_0=|w_0|,\quad p=\operatorname{sgn}(w_0)g,\quad
 q=\operatorname{sgn}(w_0)\rho L_Z(z_m),\qquad
 d=\operatorname{sgn}(w_0)\rho^2 L_Y(y_l),\quad S=\sqrt{1+\max(0,q)},
\quad \mathcal E=\varepsilon+
 {\varepsilon^3\|z_m\|^2\over S^4}+{\varepsilon^5\|y'\|^2\over S^6}.
\]
在 \(\mathcal E\) 充分小时必有
\[
   4 w_0\rho L_Z(z_m)\ \ge g^2-C'\mathcal E^{1/4},\qquad
   \varepsilon^2 |L_Y(y_l)|\ \le C' S^3\mathcal E^{1/4}.                 \tag{3}
\]
这些是必要非充分条件，常数为存在界而非给定数值。它们不排除远离全部位移高度或超出所控尺度的缺口，不判定联合稠密性和 \(d(6)\)。

## 2　正规化：让两个坏分母都留在方程之外

\(Y^h=Y_{\ge15}\) 含实际 \(Y_{15}\)。下文旗的 \(A,B\) 先作未知数，用 BG §1 由 \(Y^h\) 计算 \(k,\ell,\chi,h,u,v,\Lambda,L,H,J_0,U_0,N_0,K_0,R\)，把 BG 的 Z 改名 \(Z_0=L-uX^2-vX\)。引入独立多项式 \(Z,E\) 支持分别为中七、低四槽，实际代入
\[
                   Z=t^2 z_m,\qquad E=t^3 y_l .                         \tag{4}
\]
未知数按顺序 \(A,B,x,y,a,f,f',z,w,r,t\)。设
\[
 \theta=2r-t,\quad \alpha=\theta a,\quad J=J_0-\alpha/2-rz/h,\quad
 \eta=xX^2+yX,\qquad P=HJ+r((fX^2+f'X)L+zX^3)+\eta .
\]
当 \(tr\theta\ne0\) 时，这正是 BG (3) 的
\[
 (a,b,f,g,z,w)_{\rm old}=
 (\theta a/t^3,\ t/r,\ rf/t,\ rf'/t,\ rz/t,\ tw/\theta),\qquad
 T_{\rm gate}=P+J/t+w/(t^2\theta),\quad\beta=-\theta/(rt).
\]
从 BG §2 取 \(U=P\) 时的 \(V,Q,W,L_0,K,F,G,H_\Psi,e\)，均用 \(Y^h\) 计算。因 \([Y/P]_+\) 被删项只在次数 \(\le2\)，不影响下面各行。定义
\[
 \begin{split}
 \mathbf v^\dagger(D)&=(m,n',D_3-\chi D_8+(\ell-B)m+(k-A)n'),
       \quad m=D_6-AD_8,\quad n'=D_5-BD_8,\\
 \mathbf C&=\mathbf v^\dagger\{\alpha(hX^3V-Z_0 L_0)+\alpha^2Z_0K-\alpha^3Z_0^2+(V-\alpha Z_0)e-Q\},\\
 \hat f&=(f,f',z+vf+uf').
 \end{split}
\]
即 BG 第三个向量行加前两行的 \(v,u\) 倍。用
\[
 \mathcal L_{ij}=\operatorname{res}{(t^2Y^h+Z)X^iJ^j\over P},\quad
 M_{ij}=\operatorname{res}{Y^h X^iJ^j\over P^2},\quad
 N_{ij}=\operatorname{res}{Y^h X^iJ^j\over P^3}.
\]
以下八行与最后三行构成新系统，均令为零：
\[
 \begin{aligned}
 F_0&=K_0-\alpha^2/4+3(rz/h)^2-6r^2ff'/h,\qquad \mathbf C-3\hat f,\\
 g_0&=\mathcal L_{00}-haw+t\theta arz,\\
 g_i&=M_{i0}-\theta\xi_i,\qquad
 \xi_i=(\mathcal L_{i0}-tM_{i1}-3r\hat f_i)/w\quad(i=1,2),\\
 b_0&=\mathcal L_{01}+arzw-t M_{02}-3r\hat f_3 .
 \end{aligned}                                                         \tag{5}
\]
按 \(s=1,2,3\) 依次取 \((i,j,c_s)=(1,1,u),(2,1,v),(0,2,\Lambda)\)，
\[
 B_s=\operatorname{res}\left\{
 {(t^3Y^h+tZ+E)X^i J^j\over P}
 -{(t^2Y^h+Z)X^i J^{j+1}\over P^2}\right\}
       +t N_{i,j+2}-c_s-w C_s-tw\mathscr W_s .                          \tag{6}
\]

**不含 \(1/\theta\) 的商。** 写
\[
 \begin{aligned}
 q_{11}&=ha,\quad q_{10}=\xi_1,\quad q_9=\xi_2+P_{10}q_{11},\quad
 q_7=(V_4-A^2)q_{11}+Bq_{10}+Aq_9-aH_\Psi,\\
 Q^\circ&=\sum_{j\in\{11,10,9,7\}}q_jX^j,\qquad
 \hat e=(q_{10}+aF)X^2+(q_9+a(G-Ah))X,\\
 \mathscr W&=\left(\operatorname{res}{Q^\circ X^iJ^j\over P}\right)_{s=1}^3+
 \mathbf v^\dagger\{a(hX^3V-Z_0L_0)+a\alpha Z_0K-a\alpha^2 Z_0^2+
                       (V-\alpha Z_0)\hat e-Q^\circ\}.
 \end{aligned}
\]
在 \(F_0=g_1=g_2=0\) 上，BG (4) 和
\(M_{10}=Q_{10},\ M_{20}=Q_9-P_{10}Q_{11}\) 给 \(Q-\theta Q^\circ\) 次数不超过八且缺七次，\(e=\theta\hat e\)。
任一这样的八次式 D 都有
\((\operatorname{res}(DX^iJ^j/P))_s=\mathbf v^\dagger(D)\)，因
\(J/P=1/H+O(X^{-14}),\ J^2/P=J/H+O(X^{-10})\)。
而 \(M_{ij}=\operatorname{res}(QX^iJ^j/P)\)，余式部分次数不足。故
\[
                 (M_{ij})_s+\mathbf C=\theta\mathscr W .              \tag{7}
\]
等式无需 \(\theta\ne0\)。在有限守卫上代入 BG (7)，原 \(g_0,g_i,b_0\) 分别乘 \(t^2,-\theta/(tw),t\)，得到 (5)。最后三行原分母项沿 \(\mathbf C=3\hat f\) 为
\(-w(tM_{ij}+2r C_s)/\theta=-w C_s-tw\mathscr W_s\)，即 (6)。
留数下限也必须核对：\(\mathcal L_{00},\mathcal L_{10},\mathcal L_{20}\) 最低读到 \(11,10,9\) 槽；\(\mathcal L_{01}\) 虽读到 7 槽，但 \(J/P\) 缺 \(X^{-9}\) 故不读 8 槽。式 (6) 的第二分式最低读到 11 槽；其余未缩放的 \(M,N\) 均只读至 15 槽或更高。

所以当 \(h w tr\theta\ne0\)，(4)–(6) 的解按 BG (6) 逐门恢复**同一 Y**，无需再除任何输出槽。若 \(r\theta=0\) 则仅作辅助实解析延拓，不把该点本身当作真门。

## 3　一次消元，算出两个不同增长级的完整线性型

取位移旗，\(t=r=\rho=0,\ Z=E=0\) 时的解为
\[
 (x,y)=\bar U_0,\quad a=0,\quad (f,f',z)=2\tau(u,v,-h)/3,\quad w=w_0 .
\]
此时 \(\mathscr W=0\)。在 \(r=t=0,Z=E=0\) 上，(5) 先给 \(K_0=0,a=0\)，再按 BG (8) 给 \(x,y,\hat f\)，\(b_0\) 恒零；其未冻结的 r 主元为 \(-3\hat f_3=R_0\ne0\)。最后三行成为
\[
                    (-2w\bar N_0-(u,v),\ wR-\Lambda).                 \tag{8}
\]
前二行与 \(K_0\) 对 \(A,B,w\) 可逆，由 BG (1)。故前十行对除 t 外的十个未知数可逆（线性化先解 \(b_0\) 的 r）。先消去十变量，在 \((\rho,t,Z,E')=0\) 附近得第十一行
\[
 G_{\rm red}=\widetilde G(\rho,t,Z,E')+E_3,\qquad E'=(E_5,E_6,E_8).
\]
这是对**每个实 \(E_3\)** 的精确公式：前三个输入组和 \(E'\) 只须足够小；前三式 (6) 中仅最后一式以系数一读取 \(E_3\)。固定实际其他槽，代入 (4) 后 \(t=0\) 处恰为 \(w_0\rho\)，因为中心旗和 \(w_0\) 不依赖于 \(Y_{15}\)。

所有下列式子取位移中心值。令 \(\mathbf n=(n_1,n_2,1)\) 为唯一使 (8) 的微分在 \(dK_0=0\) 上被杀掉的行向量，此处只变 \(A,B,w\)，**固定高靶**。定义
\[
 \begin{aligned}
 \mathcal N&=2(U_0)_4(u,v,\Lambda)-(x,y,vx+uy),\qquad
 g={5\over3}\mathbf n\cdot\mathcal N,\qquad \ell_7(Z)=\operatorname{res}(Z/H),\\
 L_Z(Z)&=-{2g\over5R_0}\ell_7(Z)
 -\mathbf n\cdot\big(Z_{14},Z_{13},Z_{11}+(k-2A)Z_{13}+(\ell-2B)Z_{14}\big),\\
 L_Y(E)&=\mathbf n\cdot\mathbf v^\dagger(E).
 \end{aligned}                                                        \tag{9}
\]
注意 \(\ell_7\) 对 \(Z_7\) 系数一，\(L_Z+2g\ell_7/(5R_0)\) 对 \(Z_7\) 系数零、对 \(Z_{11}\) 系数负一，给出独立性。断言
\[
 G_{\rm red}=w_0\rho+g t+L_Z(Z)+L_Y(E)
        +O\big((|\rho|+|t|+\|Z\|+\|E'\|)^2\big).                       \tag{10}
\]

**导数核算。** 在中心微分 (5) 得
\(d\alpha=dK_0=0,\ dr=dt-\ell_7(dZ)/R_0\)；
因 \(J_0/P=1/H+O(X^{-18})\)，中七槽足够。中心的
\((N_{13},N_{23},N_{04})=\mathcal N\)，由
\[
 {Y^hJ_0^3\over P^3}=J_0^2+
 {J_0(2U_0-3\eta)-2N_0\over H}+O(X^{-9})
\]
及 BG §3 的 \(\operatorname{res}(L^3/H)=\Lambda\) 得出，使用 \((x,y)=\bar U_0\)。
固定 \(A,B,x,y\) 对 r 求导，中心有
\[
 J_r=2\tau/3,\qquad P_r=(2\tau/3)(J_0^2+D'),\quad D'\in E_{\rm free}.
\]
后式用 \(H-Z_0L-hX^3\in E_{\rm free}\)。所以
\[
                 \partial_r (M_{ij})_s=-{4\tau\over3}\mathcal N .
\]
确实，分子导数之项含 \(M_{10},M_{20},M_{01}\)，在中心均零；另
\(\operatorname{res}(Y^h X^iJ_0^j D'/P^3)=0\)，因为 \(Y^h J_0/P^3=1+O(X^{-8})\)，而 \(Y^h J_0^2/P^3=J_0+O(X^{-4})\) 缺 \(X^{-5}\)。
沿前十行，(7) 的右边是一阶以上；\(M_{ij}\) 的 \(x,y\) 导数在中心按 BG (8) 为零。因此 (6) 除去 (8) 的变化后，在一阶给
\[
 \mathcal N (dt+2dr/3)+\mathbf v^\dagger(dE)
 -\big(dZ_{14},dZ_{13},dZ_{11}+(k-2A)dZ_{13}+(\ell-2B)dZ_{14}\big).
\]
最后一向量由 \(X^iJ_0^{j+1}/P^2\) 的首几项取得。乘 \(\mathbf n\) 后，(8) 的直接高度导数为 \(w_0\)，得到 (9)–(10)。
解析性给一致的二阶 Taylor 界和相应的一阶导数界；取高部小闭邻域后，图上只需保留 \(h,w\ne0\)。

这里 g 与 BG 的 Schur 斜率相同。的确，置全部十一低槽零，(10) 对 \(\rho\) 用隐函数定理，所得支上 \(r=t+O(t^2)\)，(5) 的 \(g_0\) 给 \(a/t^2\to\operatorname{res}(Y^h/P)/(hw_0)\)。沿 \(t\ne0\) 回到 BG 的变量，旧 \(a,b,w\) 就趋于 BG §4 的中心值，故由 BG 前十行和 \(\partial_\rho=w_0\) 的唯一性，两边的 \(\rho(t)\) 相同，比较一阶即得。由 BG §5 的一般性，取高部邻域可保 \(g,w_0,R_0\) 一致远离零。

## 4　必要不等式：不用把坏分母当成真逆

先取 \(0<\varepsilon\) 小，令
\[
                 m(t)=|t|+t^2\|z_m\|+|t|^3\|y'\|.
\]
若 \(m(T)\le a_0\)（\(a_0>0\) 足够小）且实际代入 (4) 后 \(G_{\rm red}(T)\) 与 \(w_0\rho\) 严格异号，则整个 0 到 T 的闭区间都在解析域内。沿此区间第一至十行不读 \(Y_3\)，并且 \(r(0)=0,\ r'(0)=1\)：在该高度的 \(t=0\) 仍有 \(-3\hat f_3=R_0+\rho\ne0\)，恰与 (5) 的 \(tM_{02}\) 配平。故 \(\theta'(0)=1\)，\(r\theta\) 在此区间中只有有限个零点。调整 \(Y_3\) 任意小的量，避开对应于非零 t 的有限个禁值（斜率 \(t^3\)），且保留异号，即由介值定理得到真逆。异号又对整个 27 维目标的小扰动成立，允许解析域有余量；同一论证给每个扰动目标在 B 闭包内。因此原目标在其**内部**。

反之，若不在内部，则由 (10) 得到 (2) 在 \(m(T)\le a_0\) 内成立。还须防很大的 \(Y_3\) 在区间外使三次项压过误差。令 \(T_0>0\) 使 \(m(T_0)=a_0\)。在 \(\pm T_0\) 的两条不等式给
\(|L_Y(y_l)|T_0^3\le C_0\)，因为其余各项一致有界。取 \(|T|=bT_0,\ b\ge1\)，则 (2) 首行绝对值至多 \(C_1 b^3\)。而
\[
 T^6+\|z_m\|^2T^4+\|y'\|^2T^6\ \ge c_0 b^4
\]
因 \(T_0,T_0^2\|z_m\|,T_0^3\|y'\|\) 中有一个不小于 \(a_0/3\)。故可放大 C 得对所有实 T 的 (2)。独立的 \(T^6\) 项在此处有用。

以 \(T=\rho U/S\) 代入并除以 \(\varepsilon\)，放大误差项得
\[
 W_0+(p/S)U+(q/S^2)U^2+(d/S^3)U^3+
       C_2\mathcal E(1+U^6)\ge0.
\]
因 \(q/S^2\le1\)，取 \(U=\pm\mathcal E^{-1/4}\) 中三次项非正者可得 \(|d|/S^3\le C_3\mathcal E^{1/4}\)。若 \(p^2>4W_0 q\)，则 S 有界，取 \(U=-2W_0 S/p\) 并用刚得的估计，得 \(4W_0q\ge p^2-C_4\mathcal E^{1/4}\)。这证 (3)。

## 5　无需剔除任何 \(Y_3\) 的真逆

反设对 \(c\downarrow0\) 有满足 (1) 而无正则 B 逆的目标列。取高部收敛子列，保持上述一致常数，置
\[
          S_*=\max(1,\sqrt{|q|},\sqrt[3]{|d|}),\qquad t=\rho U/S_*.
\]
实际代入后，将 \(G_{\rm red}\) 乘 \(\operatorname{sgn}(w_0\rho)/\varepsilon\)，在任意有界 U 区间得到
\[
             W_0+(p/S_*)U+(q/S_*^2)U^2+(d/S_*^3)U^3+o(1).            \tag{11}
\]
收敛是 \(C^1\) 的，因为 \((t,Z,E')\) 及其 U 导数分别为 \(O(\varepsilon),O(c\sqrt\varepsilon),O(c\sqrt\varepsilon)\)，(10) 的归一化 Taylor 余项和导数都是 \(O(\varepsilon+c^2)\)。这一步完全未用 \(Y_3\) 的界。

再取子列使 \(S_*\) 有有限或无穷极限，四个系数均收敛。记极限多项式为 \(W+p' U+q' U^2+d' U^3\)，\(W>0\)。它有**简单非零实根**：

* 若 \(S_*\) 极限有限，则 \(p'\ne0,\ (p')^2-4Wq'>0\)。一、二次时显然，三次没有简单实根只可能是三重实根，届时 \((p')^2=3Wq'\) 且 \(q'>0\)，矛盾。
* 若趋于无穷，则 \(p'=0,\ q'\le0\)，因 (1) 把 q 从上界住。又 \(q'=-1\) 或 \(|d'|=1\)，故二次时有两简单实根，三次时不可能三重。

由 (11) 得到实际系统中相近的简单根，且 \(t\ne0\)。以下检验另两个分母，不能只用极限多项式。对这些根，解析解与中心偏差为 \(O(\varepsilon+c\sqrt\varepsilon)\)。用 (5) 的 \(b_0\) 除以 t，只需控制
\[
 t\,\operatorname{res}(z_m J/P)
   =t\ell_7(z_m)+O\!\left(|t|\|z_m\|(\varepsilon+c\sqrt\varepsilon)\right)
   =O(c+c\sqrt\varepsilon+c^2).
\]
因 \(azw-3\hat f_3\to R_0\)（按相应中心值），\(M_{02}\) 也趋向同一个非零量，故 \(r/t\to1,\theta/t\to1\)。于是确为 §2 的有限真门解。第一至十行可逆，第十一行的 t 导数不为零，给出完整目标邻域上的解析右逆，原有序 B 图的 27 阶 Jacobian 必满秩。这和反设矛盾，证毕。

**边界。** 例如取 \(\rho>0\) 趋零、\(z_m=z_0/\rho,\ y_l=0\)，且 \(4w_0L_Z(z_0)>g^2\)（由 (9) 可选）。则本地 \(t/\rho\) 有界的尺度上，(10) 的归一化极限为严格正的二次式，不能再强制同一支过零。但不能由此排除别的尺度、别的旗或 A、C 逆，尤其不能作为共同开缺口。

## 6　复核

同目录运行（python-flint 0.9.0）：

~~~text
python3 -B verify-scalar-gap.py --cross
~~~

日志见 crossJ44BH.log。BG §5 的高部给十一阶行列式 \(34922880\)，前十阶主子式 \(-997920\)，\(g=-8084/231\)，\(\mathbf n=(72/385,2358/385,1)\)。脚本用有理双数分别对十一行直接求导和按 (9) 取线性型，逐槽比对 \(Y_{15}\)、七个 Z 和四个 E 的 Schur 导数。跨核另换三个有理旗。再取 \(t=\pm1/13,\ r=0,t/2,t,2t\)，用三角余式反造八个不同目标逐式核对 (5)–(7)；两个 \(r=0\) 和两个 \(\theta=0\) 只核辅助式，其余四个再与原留数和原六门及其满秩 27 阶 Jacobian 复核。样本仅校验代数，统一量词来自上述证明。经典证明及精确算术，非 Lean。
