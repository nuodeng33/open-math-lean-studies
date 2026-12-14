# J44AJ　原 C 的完整正半轴：负射线紧性、带极点的有向数和单坐标分离

**终局作用。** 一般同一完整靶 Y 上，原 C 有没有真逆，等价于下述某个有理矩形的有向数非零。矩形只在八次的 6、5 槽上取；不需猜第三个旗参数 K 的上界或检查人工上盖。对大矩形不能把零和当成空，但**任一**无序逆都可被一个小矩形单独检出。计数还包含最后线性读出无界造成的成对端，不能把它们抹掉。

这里不声称已找到对一切一般 Y 都非零的矩形，也不声称 C 空等于 ABC 共同空。若有共同开缺口，它的一般点必须同时使**所有**允许矩形的式 (3) 为零。证明是经典推导加精确有限恒等式，不是 Lean。

## 1　原式及计数

用 [J44AI §§1,3](../J44AI/README.md) 的记号，特别是首一中心 Y 模 \(E=\langle1,X,X^2,X^4\rangle\) 的 27 槽，\((A,B)=(D_6,D_5)\)，\(L,Z,H,h,u,v,l,b=h/(uv),K_0\)。在下述开集内取闭有理矩形 \(\mathcal R\)：
\[
                         uvh(l-B)(h-2uv)\ne0.                     \tag{1}
\]
**允许 b 负或大于 2**。不再要求 \(0<K<K_0\)，也不除 r、s、\(\sigma\)。置
\[
 w=(d,r,s),\quad W=dZ+rX^2+sX,\quad D=H+W+c,\quad
 K=K_0+\tfrac34(d^2-2rs/h),\quad N_0w=(-hd,s,r).
\]
沿 [J44AF](../J44AF/README.md) 取正首项 \(T=\sqrt{Y/D+KD^2}\)，\(\operatorname{res}\) 为负一次系数。则 \(\operatorname{res}T=0\)，记
\[
 M_0=[T]_+,\quad G=\operatorname{res}(TL),\quad
 S=-(\operatorname{res}TX)X^2-(\operatorname{res}TX^2)X,\quad
 \Phi=\operatorname{res} Y\log(D/X^8),\quad I_7=\partial_c\Phi=\operatorname{res}(Y/D).
\]
均是有限 Laurent 运算。高残差 \(\mathfrak D,\mathfrak E\) **完全按 AI (4)**（此处 x,y 指该式的平移量，不是旗变量）：
\[
 J=x^2+y^2,\quad Z_0=2xy/b,\quad U=Z_0+KP_x,\quad V=Z_0+KP_y,\quad
 \mathfrak D=xV-yU,\quad \mathfrak E=(U^2+V^2)/4+J(KP_*-Z_0).
\]
在 \(K=0\) 也无分母。再取
\[
 M_R=1+d^2+(r/u)^2+(s/v)^2,\qquad
 \omega=\frac{Kd}{M_R^3}\max(16d^2/M_R-1,0)^3,\qquad D^\#=\mathfrak D+\omega\mathfrak E .
\]
它是 \(C^2\) 半代数剪切，改了测试射线，不改真零点。

用变量次序 \(a=(A,B,d,r,s,c,\ell)\)，定义六式
\[
             Q=(G,I_7,\ell N_0 w-\nabla_w\Phi,D^\#).
                                                                    \tag{2}
\]
最后的线性读出 \(\rho=-2\ell/3\)。另有极点图 \(t=1/\ell\)：把 a 末项换成 t，Q 中三式换成 \(N_0w-t\nabla_w\Phi\)，记为 \(a_\infty,Q_\infty\)。对光滑函数 f 记
\[
 \epsilon(f)=\operatorname{sgn}\det\frac{\partial(Q,f)}{\partial a},\qquad
 \epsilon_\infty(f)=\operatorname{sgn}\det\frac{\partial(Q_\infty,f)}{\partial a_\infty}.
\]
在一组式为零的点才使用其符号。

**定理。** 对一般 Y，下面三项都是有限和，每个点只取一次：
\[
 \boxed{ I(\mathcal R)=
 \sum_{\rm sides}\epsilon(f)+
 \sum_{\rm bottom}\epsilon(-K)+
 2\sum_{\rm pole}\epsilon_\infty(t). }                           \tag{3}
\]
* sides：\(\mathcal R\) 各侧面取向外定义式 \(f=0\)（矩形内 \(f\le0\)），取 \(Q=0,\ K>0,\ \mathfrak E<0\)。
* bottom：矩形内 \(Q=0,\ K=0\)，仅取下表中满足严格号的点。\(B^\circ=[Y/D]_++KD^2-M_0^2+2DS\)，\(\pi_i(R)=R_i-D_iR_8\)。
\[
\begin{array}{c|c}
 y=0,\ x\ne0&\pi_5(B^\circ)/v<0\\
 x=0,\ y\ne0&\pi_6(B^\circ)/u<0\\
 x=y\ne0& b>1/2
\end{array}                                                        \tag{4}
\]
* pole：矩形内 \(Q_\infty=0,\ t=0,\ K>0,\ \mathfrak E<0\)。

则
\[
 I(\mathcal R)=-
 \sum_{\mathcal R^\circ,\ Q=0,\ K>0,\ \mathfrak E=0}\epsilon(\mathfrak E).        \tag{5}
\]
右端每个点都是真 C，正负 \(q=\pm\sqrt K\) 只计一个；故该矩形内至少 \(2|I|\) 个有序实逆。反过来，一般 Y 每个无序真 C 逆都可由一个允许矩形使右边只含这一个点。

“一般”对单个固定有理矩形只删真低维半代数目标集；为同时使用一切有理矩形，可取 27 槽在 \(\mathbb Q\) 上代数独立。这里的有向数是所列方程组的符号和，不另宣称等于原参数多项式映射在整个源的 Brouwer 度。

**同靶核对。** 以 \(R=Y\bmod D\)，在 \(I_7=0\) 时
\[
   \nabla_w\Phi=(R_3-kR_5-lR_6,R_5,R_6).
\]
\(M=M_0+m\) 模 D 无七次，代入右边恰为 \(-3N_0 w/2\)（AI §3 的 \(\mathcal P(M_0-DL)=-3W/2\)）。所以低式就是 \(Y-\rho M\bmod D\in E\)，连 \(r s=0\) 都没有缺行。对 \(K>0,J>0\)，\(D^\#=\mathfrak E=0\) 唯一定 \(\mu=-(xU+yV)/(2J)\)，由 AI §3 和 AF (3) 读回 \(m=\mu-3Kd/2,\ N=qD+(mL+S)/q\)，并消去商的 E 与 D，实际门按 AF §5，\(h\ne0\)。没有换第二个目标。

## 2　为什么 (5) 不会漏掉相消的一对

一般复靶上，**A 单独分离全部无序 C 逆**。证明取 27 个目标槽为独立元。若两支的 A 相等，因特征零，偏导在代数闭包上唯一延拓，故两支有同一个协向量 \(\lambda=dA\)。记 \(m_i=\lambda(X^i)\)，E 上置零。原式
\(Y=D(M^2-N^2+\kappa D+V)+\rho M\bmod E\) 中的 \(V\in E\) 可自由改，故两支都满足 \(\lambda(DE)=0\)。

由 \(\chi=(5AB-AY_{29}-BY_{30})/2+Y_{27}/3-Y_{30}Y_{29}/6\)，在 \(\lambda(D)=0\) 中解 B，主元为 \(m_5+(5A-Y_{30})m_3/2\)。再在 \(\lambda(DX^j)=0,\ j=1,2,4\) 中解 \(D_4,D_2,D_1\)，行列式
\[
 \det\begin{pmatrix}m_5&m_3&0\\m_6&0&m_3\\m_8&m_6&m_5\end{pmatrix}
                =m_3(m_3m_8-2m_5m_6).
\]
所以 W 相同，K 相同；G 对 c 斜率 \(3\sigma/4,\ \sigma=us+vr-hd\)，定 c。余下由第 1 节回读，\(\sigma\ne0\) 也保证 \(\ell\) 唯一。两个逆至多差 N 的整体符号。

这些主元在一般源上确实非零。附程序由原式用 27 槽 Jacobian，在同一整点模 101 得行列式 20、两主元 51、70、\(\sigma=52,J=83\)，且 (1) 和 q 非零。故原图支配、一般有限；仿射源不可约，每个坏集像闭包至多 26 维。对一般纤维中两支取同 A 的代数关联，若有额外主导分量，其几何泛点就违反以上推导；故降至一般实靶仍可用。取 A 方向足够窄的有理矩形即得断言。这里的微分只用于证明分离，不要求实际先知道未知分支的导数。

## 3　主要紧性引理

**只需证负射线紧性。** 固定一般 Y，在 (1) 内的任一紧集上，
\[
          Q=0,\qquad K>0,\qquad \mathfrak E<0                       \tag{6}
\]
的 \(w,c,K\) 一致有界。包括极点图的 \(t=0\)。不主张只取前五式就有界。下证此事。记 \(R=\max(1,|d|,|r|,|s|)\)。反证时取收敛子列；旗的分母在紧集上有界远离零，\(K=O(R^2)\)。

### 3.1　需要的最高式

暂用 \(\alpha=r/u,\ \beta=s/v,\ z=\alpha+\beta,\ p=\alpha\beta\)，不改 x,y 的含义。按 \((d,r,s,c,K,m)\) 权 \((1,1,1,2,2,3)\)，有
\[
 \begin{split}
 G/(uv)&=g+O(R^2),\qquad
 g=3c(z-bd)/4-5(6dp-2bd^3)/16,\\
 \Phi^{[7]}/(uv)&=\phi,\qquad
 \phi=\sum_{j=0}^3 \frac{(-1)^{n+1}}n\binom nj c^j
 \left[a(a-1)pd^{a-2}-(a^2-3a)zd^{a-1}/2
 +((a-1)(a-3)-2(a+1)b)d^a/4\right],\\
 &\hspace{30mm}a=7-2j,\ n=7-j .
 \end{split}                                                        \tag{7}
\]
当 \(a=1\) 第一项按零。第一行余项不含 c，已代入 K；由 AI §2 的差五展开而不预置 \(p=bd^2/2\)，得第二行。特别是
\[
 \phi_z=-(c-2d^2)(c^2+2cd^2-d^4),\quad
 \phi_c=3bc^2d-8bcd^3+3bd^5-3c^2z+24cdp-2d^5+5d^4z-20d^3p.
\]
在 \(\omega=0\) 的地方，(6) 有 \(J>0\)，由 \(\mathfrak D=0\) 可选唯一 \(\mu\) 消去 AI §3 的两个横向分量，余下
\[
 \xi=\mathcal P([Y/D]_+-M^2+N^2)=fL,\qquad
 f=\mathfrak E/(KJ)<0.                                               \tag{8}
\]
于是两个实际行 \(F_i=\pi_i([Y/D]_+-M^2+N^2)/u_i\)，
\((i,u_i,\alpha_i)=(6,u,\alpha),(5,v,\beta)\)，都等于 f。精确式和最高式为
\[
 \begin{split}
 F_i&=m^2/K+(3\alpha_i+2S_{i-4}/(Ku_i))m+\pi_i(B^\circ)/u_i,\\
 F_i^{[4]}&=m^2/K+
  \left(\tfrac52d-\tfrac{5d^3}{8K}+\alpha_i\tfrac{4K-12c+15d^2}{8K}\right)m+
 K^2/4+15Kd^2/8+3c^2/4-95d^4/64+\alpha_i(5d^3-6dc).
 \end{split}                                                        \tag{9}
\]
最高式按先乘 K 理解，使用 \(p=b(d^2/2-2K/3)\) 的最高关系。

说明 (9) 及程序如何同时取 \(\mathfrak D,\mathfrak E\) 的首式。在差数 \(0,2,3,5\) 上只需形式幂 \(\epsilon=uX^2/L,\eta=vX/L\)，算到 \(\epsilon^2=\eta^2=0\)（差四和差六以上不影响所取项，差一不存在）。有
\[
 H'=H/L^2=1-\epsilon-\eta+b\epsilon\eta,\quad
 W'=W/L=d+(\alpha-d)\epsilon+(\beta-d)\eta.
\]
\(T\) 的权二除以 L、权三本身在此截断中分别为
\[
 T_2=-c/2+3W'^2/(8H')+KH'/2,\qquad
 T_3=3cW'/(4H')-5W'^3/(16H'^2)+5KW'/4.
\]
由根号展开，Y 换成 \(H^3L^2\)；a 的修正从差四起且缺差五，\(\Delta\) 从差八起。\(T_2,T_3\) 的混合项分别是 \(\operatorname{res}T,G\) 的最高式除以 uv。以 \(\widehat T_2\) 去掉混合项，
\(U'=m-[T_3]_\epsilon\epsilon-[T_3]_\eta\eta\)，则商差的权四除以 \(L^2\)，模去 \(H'\) 的常数倍后可用
\[
 c^2-3cW'^2/H'+W'^4/H'^2+W'([T_3]_1+m)-\widehat T_2^2+
                  KW'^2+2W'U'+U'^2/K .
\]
这里 \([T_3]_1\) 是常数项；来自 \(M_0\) 的权一与权三的乘积。若四项系数为 \((a_0,a_2,a_1,a_5)\)，其 \(\mathcal P\) 投影在 \((L,uX^2,vX)\) 基上为
\((a_0-a_5/b,a_2+a_5/b,a_1+a_5/b)\)。第一项加第二或第三项即 (9)。将三分量先乘 K，再取 \(m=-3Kd/2\)，得 \((KP_*-Z_0,U,V)\) 的首式；后两分量对 m 的导数的一半给 x,y 的首式。

### 3.2　大常数

若 \(|c|/R^2\to\infty\)，则 \(\nabla_w\Phi=-c^3\nabla\sigma+o(|c|^3)\)。这是 (7) 和 AI §2 的有限支撑；没有四次 c 项（最高差一）。当 \(w\ne0\) 时，低式迫 w 方向趋于 \((1,u,v)\) 的直线，故 \(|\sigma|\asymp |w|\)，用到 \(b\ne2\)。G 遂迫 \(w\to0\)；在 \(t=0\) 本来就有 \(w=0\)。

写 \(D'=H+W\)，\(R'=[\sqrt{Y/D'+KD'^2}]_+\bmod D'\)。展开得
\[
 I_7=I_7|_{c=0}-c\{2G|_{c=0}+\operatorname{res}(R'^2/D')\}-3\sigma c^2.
\]
的确 \(Y/D'^2=T|_{c=0}^2/D'-KD'\)，多项式部与负次尾相乘取留数只给 \(2G|_{c=0}\)，因为 \(\operatorname{res}T=0\)；二次系数由 \(Y/D'^3\) 得到。\(R'\) 模 E 是 \(O(|w|)\)，而 E 的平方除 D' 留数为零。代入 \(G|_{c=0}=-3\sigma c/4\) 得 \(|w|c^2=O(1)\)，故极限有 \(G|_{w=c=0}=0\)。由 AF (5) 的 c 斜率（随 K 变化不改），\(S_2,S_1\) 趋向 \(w=c=0\) 的值，x,y 有界；\(\mathcal P(B^\circ)=3c^2 L/4+O(|c|)\)。所以 \(P_*=3c^2/4+O(|c|), P_x,P_y=O(|c|)\)。

因 \(\mathfrak E<0\)，\(KP_*<Z_0\)，故 \(Kc^2=O(1),K_0\to0\)。此时剪切为零，极限 \((x-y)Z_0=0\)。但在 \(w=c=0\) 同时
\[
 K_0=G=xy(x-y)=0
\]
在二维旗上对一般 Y 不可能，依次用 \(Y_{19},Y_{15},Y_{18},Y_{17}\) 的主元（见 §4）。排除大常数。

### 3.3　斜向

余下 \(R\to\infty,\ c=O(R^2)\)。先令 \(|d|\asymp R\)。按 d 的带号权次归一，以下最高式中 d=1，其余符号表示极限。\(K=3(1-2p/b)/4\ge0\)。必有
\[
 g=\phi_c=0,\quad (\alpha-\beta)X=0,\quad
 X=\phi_z,\quad Y_*=\phi_d+bd\,\phi_p .
\]
这是 \(N_0 w\) 的方向条件，d 非零使其归一极限非零。若 \(\alpha\ne\beta\)，还须 \(Y_*=0\)。依次代入 \(c=2,-1\pm\sqrt2\)，前两项使线性三式 \(g=\phi_c=Y_*=0\) 的唯一解满足 \(z^2-4p<0\)；最后一项给一对交换的实数，K 正。设 \(D_9,E_{12}\) 是 \(\mathfrak D,\mathfrak E\) 由上节截断得的权 9、12 首式，
\[
        M'=1+z^2-2p,\qquad \omega'=K\max(16/M'-1,0)^3/M'^3 .
\]
在这最后一对上，程序验 \(D_9^2-\omega'^2 E_{12}^2\ne0\)（二次域，\(D_9/(\alpha-\beta), E_{12}\) 对称）。与 \(D^\#/d^9\to D_9+\omega'E_{12}=0\) 矛盾。

若 \(\alpha=\beta=0\)，g 强制 \(c=5/6\)，而 X 该为零却不为零。若 \(\alpha=\beta=z/2\ne0\)，代入 \(p=z^2/4\) 后三式为
\[
                g=\phi_c=zY_*+2bX=0 .
\]
用 g 分别与后两式对 b 取结式，再对 c 取结式，除非零常数为 \(z^2(3z-4)R_{11}(z)\)。\(z=4/3\) 由原三式单位理想排除。对 \(R_{11}\) 的根，用两个结式的一次子结式定 c，再由 g 定 b。脚本在 \(\mathbb Q[z]/R_{11}\) 内验主元、b、K 和 \(E_{12}\) 全是单位；Sturm 给实根 \(|z|<2\)。此时 \(D_9=0,\ \omega'\ne0\)，仍矛盾。这里剪切是必要的保护，不能只因首项横向差为零就说负射线紧。

### 3.4　\(d=o(R)\)，两槽皆大

下文剪切恒为零。若 \(|r|,|s|\asymp R\)，则 \(K\asymp R^2\)。先看 \(\alpha,\beta\) 异号。沿 \(r\partial_r-s\partial_s\) 用低式及 (7)，得到 \(c=o(R^2)\)，因最高项归一后皆为 \((\alpha-\beta)(-c^3)\) 的相应值。选 \(\alpha_i m\ge0\) 的行，则 (9) 给
\[
  F_i=m^2/K+\alpha_i m/2+K^2/4+o(K^2+R|m|)>0 .
\]
这里余项估计对任意 m 成立：二次系数精确，余下分别用多项式的最高项。与 (8) 矛盾。

若同号，\(|z|\asymp R\)，G 给 \(c=O((1+|d|)R)\)，且 \(|d|\to\infty\) 时 \(c\sim 5dp/(2z)\)。当 \(d=o(\sqrt R)\)，有 \(I_7\sim4r^3s\)，不能为零。当 \(|d|\gtrsim\sqrt R\)，有
\[
              (\partial_d+(hd/r)\partial_s)\Phi\sim12rsc^2,
\]
又与低式矛盾。具体用 \(\Phi\) 的单项 \(d^a r^P s^i c^j\) 支撑
\(33-4a-6P-7i-8j\ge0\) 且不为一。给 d、r、s、c 权 \(\nu,1,1,1+\nu\)。含 c 的项在 \(\nu=0\) 唯一首项 \(4r^3sc\)，在 \(1/2\) 仍共顶；含 d 的项在 \(1/2\) 唯一首项 \(12drsc^2\)，在 1 仍共顶，故分别求导即得。后一段 \(\Phi\) 本身至多 \(O(|d|^3 R^4)\)（两端权界），按单项计，故附加导数相对 \(rsc^2\) 为 \(O(d^2/R^2)\)。

### 3.5　单轴

令主槽 \(P=r\) 或 s，另一槽 n；\(|P|=R,\ n=o(R)\)。有
\[
 n=O((1+d^2+K)/R),\qquad
 c=O(R+|d|(d^2+K)/R).
\]

* 若 \(|d|\gg R^{2/3}\)（此处 \(\gg\) 表示比值趋无穷），\(K=O(d^2)\)，则 \(c=o(d^2)\)，且 \(I_7\sim 5(vr+us)d^4\ne0\)。核对：单项 \(d^aP^i n^j c^k\) 满足 \(2a+3i+j+4k\le11,\ a+i+j+2k\le5\)，两端同时取等时除 \(Pd^4\) 外均含 c。使用 \(n=O(d^2/R)\)，在 \(R^{2/3}\) 与 R 间比较即得。
* 若 \(\sqrt K\gg R^{2/3}\)，上项已排除 \(|d|\gtrsim\sqrt K\)，故 \(d,n=o(\sqrt K), c=o(K), |P|=o(K^{3/4})\)。取**另一槽对应的行**：P 为 r 取 5，为 s 取 6。在该行 \(\pi_i(B^\circ)/u_i=K^2/4+o(K^2),\ S_{i-4}=o(K^{3/2})\)。于是 (9) 第一式配方后仍严格正。核对：按 AF (6) 的物理权，给 d、r、s、c、K 权 \(4,6,7,8,8\)，两式上界分别为 \(24-i,20-i\)，与上界差一的项没有。改给 d、P、n、c、K 权 \(1,3/2,1,2,2\) 后上界分别为 4、3，顶项中不含前四个变量的只有第一式的 \(K^2/4\)（由 (9) 读出，或令 \(W=c=0\) 直接求 \(K^2\) 系数）。
* 只剩 \(\sqrt K,|d|=O(R^{2/3})\)，所以 \(n=O(R^{1/3}), c=O(R)\)。此时 \(|\sigma|\asymp R\)，解 \(c=c_G\)。固定 K 及旗的 A、B，用 \(2Pn=h(d^2+4(K_0-K)/3)\) 表 n；低式和 \(I_7=0\) 保证代入后的 \(\Phi\) 对 \(P,d\) 都驻定。**尽管 K 可变**，此处仍可用 AI §2 的轴面：把 n 权统一放宽为 \(1/3\)，c 权 1，在 d 权 \(0,1/2,2/3\) 三处逐项验顶面全不变且不含 n。s 轴在 \(|d|=O(\sqrt R)\) 时仍有 \(c/s\to-v/(2u)\)：\(Kd=O(R^{11/6})\)，G 的二次项在该轴由 AF (5) 给 \(3vs^2/8\)。所有这些估计对固定 K 的 \(R\partial_R\)（固定 d）和 \(R^\nu\partial_d\)（\(|d|=O(R^\nu)\)）保持：n 为上述商，\(|\sigma|/R\) 远离零，G 的分子是有限多项式；主项用 \(d/R^\nu\) 表示时也可沿固定此比的径向升 R。

  具体地，r 轴最外面 \(\Phi/r^5\) 首式为 \(-2v t_1^2+10l t_1/3+2(l-B)/5,\ t_1=d^3/r^2\)，判别式正且无零根。s 轴三个尺度的首式依次为
  \[
       -2u s d^6-10s^3d^3/3,\qquad
       s^3d(-10d^2/3-2vs/u),\qquad s^4(C-2vd/u).
  \]
  C 与 d 无关。故各面非零缩放坐标上的首式及其切导不能同时零；最小面包含零坐标亦如此。沿固定缩放坐标的径导给正权倍，因而不能驻定。相邻尺度之间用唯一共顶单项，s 轴依次 \(-10s^3d^3/3,4ds^3c\)，r 轴内侧为常数倍 \(r^5\)；其余项至少一端严格低，用两端比值分别趋零、无穷即得小量。这里 \(4ds^3c\) 中 c 有上述非零极限比，求 \(d\partial_d\) 即可，理由同 AI §2。

这就证完紧性。它不依赖预设 \(m,\ell\) 有界，也没有从 \(\sigma=0\) 除过去。

## 4　横截、零面和极点

固定矩形，按面作一般性检验。先取前五式。\(Y_{15}\) 在 G 上主元 \(1/2\)，\(Y_{7},Y_{6},Y_{5},Y_3\) 依次控制 \(I_7,\partial_s\Phi,\partial_r\Phi,\partial_d\Phi\)，三角且对角为一。在 \(t=0\) 改用 w 的三主元（\(h\ne0\)）。另有 \(Y_{19}\) 对 \(K_0\) 的主元 \(-1/h\)。再按 AI §4，用 \(Y_{18},Y_{17}\) 独立动 x,y，用 \(Y_{14},Y_{13},Y_{11}\) 动 \(P_*,P_x,P_y\)，用较低槽复位前式。各主元对 (1) 的符号分量没有选择。由半代数 Sard，前五式留二维光滑面，截侧、截 \(K=0\)、截 \(t=0\) 均按相应余维；以下也是同一个一般性约定：

1. 正 K 且 \(J>0\) 时 \(\mathfrak D,\mathfrak E\) 以横向量和 \(P_*\) 独立可动；剪切不破坏秩。曲面内的 \(J=0\) 可保留，此时不在负射线上；若又有 \(\mathfrak E=0\) 则 \(P_x=P_y=0\)，共多四式，一般排除。故真零点正则，避开侧面及 \(t=0\)。负射线也横截，避各棱。有限 \(\ell\) 且 \(w=0\) 在前五式内多三式，一般没有。
2. \(K=0\) 处 \(D^\#=(x-y)Z_0\)，三种标记简单，避开侧面和 \(t=0\)；\(x=y=0\) 及 (4) 的等号一般没有，最后一种用 \(Y_{27}\) 动 \(2\chi-AB\) 再复位。沿 \(D^\#=0\)，用 AI §4 的恒等式
\[
      (J-Z_0/2)\mathfrak D+(x-y)\mathfrak E=K T_0
\]
把左边改成 \([x-y-\omega(J-Z_0/2)]\mathfrak E\)。由于 \(\omega=O(K)\)，在两轴上 \(\mathfrak E/K\) 的极限仍分别是 \(x^2\pi_5(B^\circ)/v,\ y^2\pi_6(B^\circ)/u\)。对 \(x=y\ne0\)，\(\mathfrak E=-2x^4(2b-1)/b^2\)。每个标记只有一支进入正 K，且恰按 (4) 取舍。这里用行列式符号，不照搬 AI 在 \(b>0\) 时的轴符号。

于是 (6) 的闭包在把 \(\ell\) 补为实射影线后是紧的，且只在真根、侧面、入选的底标记有端点。取正则参数切掉 \(K<\epsilon\) 及 \(|\ell|>1/\epsilon\)。以六行微分在前定向，\(\psi\le0\) 处的边界号恰为 \(\epsilon(\psi)\)（这里 \(\epsilon(f)\) 表符号，切除宽度另取正小数）。在 \(t\ne0\) 的交叠上，变元 \(\ell=1/t\) 给 \(-1/t^2\)，三式各乘 t，故变换后的行列式等于原系的 \(-t\) 倍。在 \(t\to0^+\) 的外向函数可用 \(-t\) 加常数，在 \(t\to0^-\) 用 \(t\) 加常数；折回有限 \(\ell\) 系，两端都给 \(\epsilon_\infty(t)\)。这就是 (3) 的 2，**不是** N 换号的 2。各端有限且横截，故小切除不漏端；紧有向一维流形的边界符号总和为零，得 (5)。

## 5　复验和剩余义务

~~~sh
python3 -B verify-all-K-ray.py
PYTHONPATH="$D/synthesis:$D/a_exchange/boundary_chart:$PYTHONPATH" python3 -B verify-all-K-ray.py --cross
~~~

首命令用 SymPy；跨核加 python-flint 和 [固定上游 degree32](https://github.com/nuodeng33/open-math-lean-studies/tree/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32) 作为 D。跨核从 12 个原 C 输入核读出，再有 108 个不要求满足 G 的参数值，直接按原商取差分核最高式。有限样本不替代上面的符号推导。

余下直接问题：能否由同靶结构迫出某个矩形非零，或在保证所有矩形均零的明确普通靶上，同时认证 A、B 无实逆？即使 C 的单坐标分离已知，没有任何一项允许把单个大盒的零度当作排空。
