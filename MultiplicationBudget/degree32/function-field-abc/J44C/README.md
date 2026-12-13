# J43/J44：B/C 联合有限旗紧化与 C 的临界势

沿 [J44V](../J44V/README.md)、[J44D](../J44D/README.md)、[J44K](../J44K/README.md) 及 [J44R](../J44R/README.md)。以下都是**全部槽同一个 Y**，不在若干低槽的投影上作结论。取
\[
 u=2k-A,\ v=2l-B,\ p=uv,\ \beta=p/h,\ \delta=Q_*/h,\quad
 W=wL+(R-w)n+(S-w)m,\quad n=uX^2,\ m=vX,
\]
\[
 Q(W)=2pRS-hw^2=h\delta,\quad
 g(W)=(pS,pR,\sigma),\quad\sigma=p(R+S)-hw.
\]
令 \(\mathcal U\) 是目标和有序旗 \((Y,A,B,c)\) 的下列开域：
\[
 huv\,l(l-B)\ne0,\qquad
 \text{不同时有 }\ \delta=0\ \text{和 }\ \alpha(2\beta-1)=0.           \tag{1}
\]

**联合定理。** 在 \(\mathcal U\) 的任意紧集上：

* 有序 B 的非常数形状 \(D_0,P\) 共同有界；常数及其它参数不必有界。用 J44R (1)–(3) 得到 proper 的关联闭包。
* C 的完整八次因子 \(D=D_0+\gamma\) 和平均十二次因子 M 共同有界；半差不必有界。用 J44R §3 的平方读出和四种条件得到 proper 的关联闭包，保留 \(q=-\alpha/2\)，\(q^2=K\)。
* 因此两套闭方程的投影并集**正好**是两有序图在该开域的相对闭包。无需猜测一个形状截断半径，也不要求 \(\sigma\) 有固定符号、同一驻点延拓或半差不过零。特别是 \(\alpha=0,\delta\ne0\) 这一整层不再是紧性障碍。

其中 C 的 \(W\) 在 \(huv(l-B)\ne0\) 的紧集上已经有界，不需 (1) 的其余条件。C 逃逸到 \(|\gamma|\to\infty\) 的极限在此至多满足下面两者之一：
\[
\begin{array}{ll}
 W=0,\ \delta=\alpha=0,\quad 0<\beta\le2;\\
 W=wL\ne0,\ \delta=0,\quad\beta=1/2,\quad w^2=\alpha^2 .
\end{array}                                                            \tag{2}
\]
这里是必要条件，不断言实际有这些逃逸。本定理不是三图全局 proper 或稠密；还没有处理旗本身无界、(1) 外的极限和 A 的联合补偿。

## 1　C 的势和高行控制

原 C 为
\[
 Y=D\{M^2-(qD+U)^2+\kappa D+V\}+\beta_0 M\pmod E,\quad
 U\in E_+,\quad V\in E .
\]
有序选择是 \(P=M+qD+U\) 去常数，故 \(M=H(L+a)+v_M,\ H=H_0-W/3,\ a=c+\alpha/2,\ v_M\in E\)，且 \(D_0=H+W\)。模 D 的余式直接迫
\[
 \operatorname{res}(Y/D)=0,\qquad
  (\operatorname{res}(Yi/D))_{i=n,m,L}=-\beta_0 g(W).                   \tag{3}
\]
确因 \(M\bmod D\equiv-WL\bmod E+\langle D\rangle\)，且三个正次因子相乘除 D 的留数同除 \(H_0\)，差至多零次而缺负一次。于是
\[
               \Phi(W,\gamma)=\operatorname{res}\{Y\log(D/X^8)\}
\]
在 \(Q(W)=h\delta\)、\(\gamma\) 自由的曲面上驻定：γ 导数为零，三条 W 导数是 (3) 的 \(2/3\) 倍。只用必要性，不假定每个驻点都是原逆。

令 \(\mathcal P=P_0\) 为 J44V (4) 的无斜率势，\(\Delta=Y-H_0^3J(J+\alpha)\)。还需要
\[
 \sigma(\gamma-\Delta_{24}-w^2/3-\alpha w/3)=-3\mathcal P'_L .
                                                                          \tag{4}
\]
为看清此式不除 \(\alpha,\sigma\)，写 J44R 中 \(v_P=sL+t+Z,\ e=e_\perp+\zeta L\)。24 槽直接给
\(\Gamma=\gamma+\zeta=\Delta_{24}+w^2/3-\alpha w-2s\)。
用 J44V (6) 在 \(P\) 处取乘子 \(e+4\alpha W/3\)。原 C 式中不含 P 的低余项至多 16 次且缺 15 次，故乘 \(dP/P^2\) 无留数；其余商尾 \(D_0,E\) 对这七个方向也都无留数。由 J44V (5) 在固定 t 和 s 的 L 方向微分，
\(\mathcal P'_L=(2s+\zeta+4\alpha w/3)\sigma/3\)：乘子中 \(E_2\) 部分所配的约束恒定，L 部分所配的是 \(-Q/6\)。代回即 (4)，包括秩退化点。

在 \(Q=h\delta\) 上，由 J44D (7)
\[
 (\mathcal P_4)'_L=w^2\sigma/9-5h w^3/81-2wQ/27,\qquad
 \gamma\sigma=(\Delta_{24}+\alpha w/3)\sigma+5h w^3/27+2wQ/9
                        -3(\mathcal P_{\le3})'_L .                       \tag{5}
\]
这是轴上抵消平方项、斜向限制 γ 尺度的共同式。

## 2　斜向无穷不可能

全程取参数收敛子列，公式中的极限常数用同一字母。若 W 无界，且 w 在其最大尺度上，由二次式知 \(|R|,|S|,|w|\) 同阶。令
\(b=h/p,\ t=(R+S)/w,\ z=\gamma/w^2\)。
由 (5) 有 \(z(t-b)\to5b/27\)。给 W 权一、γ 权二，\(\Phi\) 至多七权：权八项恰零次且缺负一次。零锥上最高部为 \(p w^7 f(t,z)\)，其中
\[
 f=-\frac2{15309}\big[
 5103(t-b)z^3-4536b z^2+(7056b-5040t+2016)z
                      -1088b+896t-384\big].
\]
具体，置 \(k'=7-2j,\ j=0,1,2,3\)，对数系数为
\((-1)^{k'+j+1}\binom{k'+j}{j}(2/3)^{k'}/(k'+j)\)，乘以
\(\operatorname{res}(W^{k'} L^2/H_0^{4-j})/(p w^{k'})\) 后给 \(z^j\) 的系数。四个留数依次为
\(17b-14t+6,\ 7b-5t+2,\ b,\ t-b\)，只需展开至五阶并代 \(2RS=bw^2\)。

若 \(|z|\to\infty\)，不用把有界 z 的极限硬套到无穷。直接展开 \(\partial_\gamma\Phi=\operatorname{res}(Y/D)\)，其 γ 二次项系数**恰为** \(\operatorname{res}(Y/D_0^3)=-2\sigma\)，更高项为零。故
\[
 \frac{\partial_\gamma\Phi}{p w^5 z}\ \longrightarrow\
                     -10b/27+32b/27=22b/27\ne0 .
\]
否则 \(t\ne b\) 且 \(z=5b/[27(t-b)]\) 在极限成立。用 \(w,\xi=R/w,z\) 作自由参数，
\(S/w=b/(2\xi)+O(w^{-2})\) 是精确有理展开，主项可逐项微分。由三个偏导为零依次有 \(f=f_z=0\)，且 \((R/w-S/w)f_t=0\) 在极限成立。把所示 z 代入 \(f,f_z,f_t\)，清分母并除尽 \(t-b\) 得 \(P_1,P_2,P_3\)。对称时 \(b=t^2/2\)，前两个多项式代入后首一 gcd 为 t。否则对 t 消元，\(\operatorname{Res}_t(P_1,P_3)\) 与 \(\operatorname{Res}_t(P_2,P_3)\) 的首一 gcd 为 \(b^3\)。两者均不容 \(b\ne0\)。这些未特化等式由附带脚本精确核验。

## 3　两条轴需要不同的权

设 \(N=\max(|R|,|S|)\to\infty,\ w=o(N)\)。一轴大小为 N，另一为 \(O((1+w^2)/N)\)，\(|\sigma|\asymp N\)。故 (5) 给
\(\gamma=O(N+|w|^3/N)\)。
本节临时置 \(a_1=2w/3,\ r=2uR/3,\ s=2vS/3,\ Z_0=\max(N^{1/3},\sqrt{|w|})\)，其中 \(rs=h(a_1^2+4\delta/9)/2\)。用 \(\theta=X^{-1}\)，则
\[
 D/X^8=1+A\theta^2+B\theta^3+(H_{04}+a_1)\theta^4+\chi\theta^5+
 (H_{02}+r+(A-k)a_1)\theta^6+
 (H_{01}+s+(B-l)a_1)\theta^7+\gamma\theta^8 .
\]
取 \(Y/X^{32}\) 乘其对数的第 33 项。大轴、\(a_1\)、小轴、γ 依序给权 \(3,2,2,4\)，量级至多 \(Z_0\) 的相应次幂，小轴和 γ 还是严格小阶。权 16 需要仅损失一阶：R 大时不存在这种奇次项，S 大时只能取一次 \(s\theta^7\)，余下 26 不能全用 4 和 8 填满。权 15 的主项（去掉严格小阶）为
\[
\begin{array}{ll}
 R\text{ 大}:& -2r\{15v a_1^6-25l a_1^3 r^2+3(B-l)r^4\}/15,\\
 S\text{ 大}:& -2u a_1^6 s-10 a_1^3 s^3/3 .
\end{array}                                                            \tag{6}
\]
例如 R 大取 \(x=\theta^2,\ F=1+a_1x^2+r x^3\)，正是
\([x^{15}]\{Y_{29}\log F+(B+(B-l)a_1x^2)/F\}\)。
S 大的线性 s 项用 \(Y_{30}-7A+6(A-k)=-2u\)，三次项来自对数中三个 \(s\theta^7\)。

**沿约束微分不能丢掉小轴。** 小轴偏导至多 \(O(NZ_0^{10}+Z_0^{12})\)。因它取逆级数的第 26 或 27 项，最大权 13 非用大轴不可（26 不能只由 4、8 组成，27 要有一次 7）。小轴对大轴及对 \(a_1\) 的偏导各为 \(O(Z_0^4/N^2),O(Z_0^2/N)\)。用 \(Z_0^2=o(N)\)，链式项分别为 \(o(Z_0^{12}),o(Z_0^{13})\)。普通偏导其余小阶项按单项式同理。于是把 (6) 的大轴和 \(a_1\) 分别除 \(Z_0^3,Z_0^2\) 后，两个首部偏导都须在非零极限对上消失。

R 大不可能：两端系数非零，按 \(a_1^3/r^2\) 的二次式判别式为 \(180(B-3l/2)^2+580l^2>0\)，不存在非零重根。S 大时若 \(a_1/Z_0^2\) 极限非零，两个偏导也不可能同时零，直接用 \(u\ne0\) 代入即可。

只剩 S 大且 \(a_1=o(N^{2/3})\)，故 \(\gamma=O(N)\)。若 \(|a_1|\to\infty\)，在 \(\partial_\gamma\Phi\) 的第 25 项中有
\[
 4s^3a_1+O(N^3+N^2 a_1^2+N|a_1|^4+|a_1|^5).
\]
这里按 s 和 γ 的个数 \(3,2,1,0\) 计剩余预算，\(r=O((1+a_1^2)/N)=O(|a_1|)\)，六个四阶项独剩一阶不贡献。主项不能消失。若 \(a_1\) 有界，由 J44D (7) 的三次部直接得 \(\mathcal P'_L\sim v^3 S^2/9\)，四次部的导数仅 \(O(N)\)。故 \(\gamma\sim-v^3 S/(3p)\)。固定 γ 沿约束对 \(a_1\) 微分，主项为 \(4s^3\gamma\)：第 29 项取三次 7 和一次 8，另两项的预算 27、26 填不下四个大因子，小轴链式项还乘 \(O(1/N)\)。这也不为零。至此 W 全部有界。

## 4　八次常数与平均因子：平方差的符号

从现在起 W 有界。若 \(|\gamma|\to\infty\)，则 (3) 先给 \(\sigma\to0\)。又
\(\operatorname{res}(Y i/D_0^4)=C_3(L,L,i)\)，故 (3) 的三向量除 \(\gamma^3\) 趋于 \(-g(L)\ne0\)。因为 g 可逆，W 的极限要么为零，要么平行 L；后者非零时必有 \(\beta=1/2\)。两者均有 \(\delta\to0\)。

下面同时控制可能发散的平方项。写 \(U=zL+x'X^2+y'X,\ M_0=M(0),\ K=q^2\)。
令 \(N_0=M-M_0+\gamma L/2\)，这是有界的：高于 12 次的 \([Y/D]_++KD^2\) 给出 M 的全部正次，故
\[
 N_0=[\sqrt{Y/D_0+K D_0^2}]_{>0}.
\]
确因以 γ 展开首一形式平方根，线性项的正次等于 \(-\gamma[\sqrt{Y/D_0^3}]_{>0}/2=-\gamma L/2\)，二次及以上皆无正次。设
\[
 C_0=N_0^2-KD_0^2-[Y/D_0]_+,\quad
 C_1=[Y/D_0^2]_+-N_0L-2K D_0,\quad
 C_2=L^2/4-[Y/D_0^3]_+-K.
\]
用 \(A_{10}=A+k,\ A_9=B+l\)，比较原 C 的多项式商 12、10、9 槽得
\[
\begin{aligned}
 2M_0 &=2qz-(C_0)_{12}-\gamma(C_1)_{12},\\
 2q(x',y')&=\big((C_0)_i-A_i(C_0)_{12}\big)_{i=10,9}-\gamma(uR,vS).
\end{aligned}                                                          \tag{7}
\]
确因 \(C_1=a H_0 L-W L^2+\{\deg\le8\}\)，而 \(N_0\) 最高四槽同 M。将 J44R 的 \(\pi_D\) 按同样的 6、5、3、8 四个系数作用于任意次数，得
\[
\begin{aligned}
 \pi_D(U^2)
 &=\pi_D(C_0+\gamma C_1+\gamma^2 C_2+2M_0N_0-2qD_0U)\\
 &=-3\gamma^2\pi_D(L^2)/4+O(1+|\gamma|+|qz|).
\end{aligned}                                                          \tag{8}
\]
这里丢掉的项在 \(E+\langle D\rangle\) 内，且 \([Y/D_0^3]_+-L^2\in E\)。估计用 (7)，不假设半差有界。

若 \(|\gamma|\to\infty\)，置 \(T=z^2+3\gamma^2/4\)。将 (8) 的前两行与第三行减去前两行的 \(l,k\) 倍写出：
\[
       2zx'=-uT+o(T),\quad 2zy'=-vT+o(T),\quad 2x'y'=hT+o(T).
\]
相乘相除可知 \(z^2/T\to\beta/2\in(0,1]\)。当 W 趋零时 (7) 迫 \(q\to0\)。若 W 趋于非零 \(wL\)，则 \(\beta\to1/2,\ z/\gamma\to\pm1/2\)（再取子列），由 (7) 得 \(w=\pm2q\)。这证出 (2)。故在 (1) 中 γ 有界。此时 (7) 给 \(qx',qy'\) 有界。若 \(|qz|\to\infty\) 则 \(U/z\to L\)，在 (8) 除以 \(z^2\) 后迫 \(\pi_D(L^2)=0\)，与首坐标 u 非零矛盾。故由 (7) 得 \(M_0\) 有界，M 全部有界，C 可用 J44R §3。

## 5　B 补上 \(\alpha=0,\delta\ne0\)

为与 C 在同一开域取闭包，说明 [J44K](../J44K/README.md) 的估计怎样不用 \(\alpha\) 作分母。只须检查实际有序 B 的任意序列，允许 \(\alpha\to0\)。J44D (5) 第一式保留为 \(\alpha h d=\cdots\)，不先解 d；其它三式及 J44K (4) 仍逐字成立。相应地，求斜率的两个式子一律读作给出 \(\alpha x,\alpha y\)。以下大写 M 表示斜率大小，不是 C 的平均因子。

令 \(r=\max(1,|R|,|S|,|w|),\ M=\max(|x|,|y|)\)。J44K §3 的大倾斜论证在 \(M/r^2\to\infty\) 时仍给
\[
            s=o(M),\qquad d=O(r M),\qquad
         \min(|x|,|y|)=O(r+r^4/M).                                    \tag{9}
\]
具体，那里若 \(|s|\asymp\max(M,|s|)\)，则 \(x,y\sim-s/3\)，\(\alpha h d\sim2p x y\) 与 G 给的 d 上界已矛盾，只用 \(\alpha\) 有上界。再由同一式估计 xy 得 (9)。所以 W 有界、M 发散时仍由 \(G_n\) 或 \(G_m\) 的非零平方项排除。斜向无穷的 J44K §§3–4 不变：大倾斜给 \(M=O(r^{5/2})\)，四次首部在锥上驻定迫 \(\beta=2,R/w=S/w=1/2\) 于极限，表 (7) 的三种矛盾均不除 \(\alpha\)。其中由 \(d=O(r^3)\) 推导 \(xy=o(r^4)\) 只需 \(\alpha d=O(r^3)\)。

轴向若 \(\alpha\) 极限非零已由 J44K 解决。现取 \(\alpha\to0\)，沿 J44D §§3.2–3.3 在必要时交换两轴，记 \(N=|R|\to\infty,\ w=o(N)\)。该处由势求导的主式乘回 \(\alpha\) 后直接是连续恒等式的渐近式，因 \(\sigma\sim pR\)，不需任何一致的 \(\alpha\) 下界。

* \(|w|=O(\sqrt N)\)：由 J44D (8)–(9) 知 \(\alpha y\sim9\rho_0R^2/p,\ \rho_0\ne0\)。故 (9) 给 \(M=|y|\gg N^2,\ x=o(N^2)\)（本节 \(\gg\) 指比值趋无穷）。\(G_J\) 的一次系数渐近 \(2p R y\)，常数至多 \(O((N^2+\sqrt N|x|)M)\)，且 \(s=o(M)\)，从而 \(s=O(N+|x|/\sqrt N)=o(N^{3/2})\)。沿该节权预算，\(G_n\) 除 \(2p d y'\) 皆 \(O(M^2)\)，故 \(d=O(M)\)。这里允许交换轴后 \(R_3(nm^2)y^2\) 也在同一大阶，不假设它消失。于是 \(G_m=c_m y^2+o(M^2)\) 不可能。
* \(\sqrt N=o(|w|)\)：由 J44D §3.3，
\[
 \alpha x\sim-5 Rw^2/9,\qquad
 \alpha y=5w^3/27+9\rho_0 R^2/p+o(N^2+|w|^3).
\]
于是 \(M=|x|\gg N|w|^2,\ y=o(N^2)\)，必有 \(|w|^3\asymp N^2\)。置 \(z=N^{1/3}\)，则 \(M\gg z^7,\ S=O(z),\ d=O(z^3 M),\ \alpha d=O(z^{10})\)。用 \(\alpha h d\) 展开，其余项除 xy 外均 \(O(z^{10}+M)\)，给 \(y=O(1+z^{10}/M)=o(z^3)\)，故 \(b_m=O(z^4)\)。\(G_J\) 一次和常数项各为 \(O(zM),O(z^7M)\)，所以 \(s=O(M/z^2+z^2\sqrt M)\)。在 \(G_n\) 中 \(d y'=O(z^6M)\)，含 s 项 \(O(zs^2+z^7|s|)\)，其余扣除 \(c_n x^2\) 为 \(O(z^{11}+z^6 M)\)，均为 \(o(M^2)\)。仍矛盾。

故 W 和两斜率均有界。若 s 发散，\(G_J\) 先迫 \(\sigma\to0\)。J44K (4) 三行取 \(i=n,m,L\)，给
\[
            0=-s^3g(L)+2ds\,g(W)+O(s^2+|d|).
\]
因为 \(\delta\) 极限非零，\(g(W)\) 离零；于是 \(d/s^2\) 有界且极限非零，W 极限必平行 L，结合 \(\sigma\to0\) 迫 \(Q(W)\to0\)，矛盾。故 s 有界。d 可以发散，但 P 去掉常数后只需 \(W,t,s\)，这正是 J44R (3) 所补的情形。

## 6　闭包量词与复验

J44R 的反向逼近在 \((Y,A,B,c)\) 中连续：C 平方图里 \(q^2=K\)，取有序 q，c 可由 \(M+qD\) 的 8、6、5、3 槽及前缀连续恢复，不读取可能发散的 \(U\in E_+\)。因此在 (1) 内任意紧参数集上，先取稍大的紧邻域，用上面对真逆的一致有界性，再对 J44R 的每个关联极限取逼近序列，即得闭解集的同一有界性。有限维闭有界即紧。故两套关联投影 proper，投影与相对闭包可以交换。特别空纤维若在这里认证，只排除了此旗域的这两图；不能据此说 A 或其它旗也空。

复验需 python-flint 0.9.0 和相邻 J44V/verify-saddle.py，D 为上游 ebd7f53001554bc0566b20fc881f3adabeaf2797 的 MultiplicationBudget/degree32。
~~~sh
python3 -B verify-critical-potential.py
PYTHONPATH="$D/synthesis:$D/a_exchange/boundary_chart:$PYTHONPATH" python3 -B verify-critical-potential.py --cross
~~~
脚本重建未特化斜向 Laurent 系数、消元 gcd、两轴的对数首部与小尺度系数；另有 16 份精确有理原 C 全槽交叉，含 \(\alpha=0,W=0,\sigma=0\)。B 的底式复验见 J44D、J44K。一般估计、紧性与闭包为经典证明，不是 Lean 或数值测试归纳。
