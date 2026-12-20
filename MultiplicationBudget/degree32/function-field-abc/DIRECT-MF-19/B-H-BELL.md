# h→0，B−ℓ→0 的 X 轴，Y21 主元

接 [B-H-AXIS](B-H-AXIS.md)。假设有界两旗、目标与 θ 的列，
\(h\to0,\ B-\ell\to0,\ p q\) 离零。用 [B-AXES](B-AXES.md) 的剪切
\(X=v_{\rm old}-(A-k)u,\ Y'=d_{\rm old}-(B-\ell)u\)，
B-GROWTH 的正规三元 \(S,E,T\) 和系数 \(G,P,Q,C_{\rm pot},J\)。
假定 \(R=|X|\to\infty,\ Y'=o(R)\)，且由 B-H-AXIS 已有
\[
 u,\alpha=o(R^{2/3}),\quad
 w,E=o(R^{4/3}),\qquad S=o(R^{5/3}).                                  (1)
\]
此处尚未给 T 设上界。在以下一般高部条件下本页排除这一端，允许任意有界的 \(Y_{20},\ldots,Y_3\)。
不需要对 σ 作下界，也不假定 h 与 α 的倒数能留在同一开图中。
所有界按模，允许复列并取子列。

在极限取 \(B=\ell=Y_{29}/5\)，由 \(h=0\) 再唯一确定 A，
因为 \(h=5p q/8-H_{\rm high}/2,\ q=-\ell\ne0\)。
设 \(\Theta=\theta-\theta_0,\ \theta_0=2Ak^2\ell-B\ell^2-\chi k^2\)，
用这对旗的极限高量取常数
\[
 C=(\Theta+\sigma/2)/\ell,\qquad
 \Delta=\frac{-15 A^2\ell+30Ak\ell+4Y_{25}+25 k^2\ell-16\ell Y_{28}}{12\ell}.
\]
C 与 θ 无关，因 \(\partial_\theta\sigma=-2\)；
C 对 \(Y_{23}\) 的斜率 \(1/(2\ell)\)，Δ 对 \(Y_{25}\) 斜率 \(1/(3\ell)\)。
先要求 \(C\Delta(3C^2-16\Delta^3)\ne0\)，最后再删一个
由 \(Y_{21}\) 主元给出的真代数集。

## 1. 二次伸缩与支撑核查

取正尺度
\[
 Z=\max(R^{1/3},|u|,|\alpha|,\sqrt{|h|R},|S|/R,\sqrt{|E|}),\qquad
 K=\max(R,Z^2),\qquad b=B-\ell .
\]
故 \(Z=o(R^{2/3})\)。第一商行给
\[
 2XY'=hu^2+O(R+|\alpha|),\qquad
 C_{\rm pot}=\Phi_{tw}/2=\alpha\Theta/2,\qquad
 G_w=\alpha\Theta-\sigma\partial_w dt ,
\]
其中 dt 是 B-GROWTH 换 T 时加回的多项式。
设 \(\partial_{u,X,Y'}C_{\rm pot}=3(H,-y,-x)\)，则
\(H=hu+O(1), x=X+O(1),y=Y'+O(1)\)，并有
\(H=O(1+Z^3/R),Y'=O(K/R),y=O((1+Z^3/R)Z/R)\)。
最后一个界用 C 关于 y 的系数 \(-3x\) 及 \(C_{\rm pot}=O(Z)\)。
商向量 \((r_0,r_1,r_2)\) 与 \((-H,y,x)\) 平行。
这里 r 按 \((\bar3,5,6)\) 次序，用独立 α 作长除法，不清去 h。
w 项始终平行，不改两条比例式。

断言
\[
 b=O(Z^3/R^2),\qquad w=O(K).                                         (2)
\]
先取 \(w=0\) 的 r，直接展开其支撑有
\(r_2=O(RK),\ r_1+3bX^2=O(Z^3)\)。
因 \((y/x)RK=O(Z^3)\)，由 \(r_1=yr_2/x\) 得首式。
再令 \(\Psi=J+PS+QE+C_{\rm pot}S^2+E^3/3-kES^2-\ell S^3/3\)。
当 \(w=O(K)\) 时，逐系数有
\[
 \Psi_{Y'}=O(R^2 K^2),\quad\Psi_w=O(R K^2),\quad G_{Y'}=O(R K).
\]
其中 \(G_{Y'}\) 对 w 仿射，斜率 \(-6x\)；
\(\Psi_w\) 二次项系数为 \(3q X+o(R)\)。
若 \(|w|\gg K\)，从 \(T G_{Y'}+\Psi_{Y'}=0\) 和三次上界得
\(T=O(RK(|w|/K)^2)\)。故 \(|T G_w|=o(R|w|^2)\)，
因为 \(G_w=O(Z)\)。这与 w 行的二次首项非零冲突。证 (2)。

**各项支撑如何复算。** 以下权按
\(u,X,Y',w,S,E,T,\theta,A,b,k,\ell,h,\alpha\) 排列，
中间未写的所有固定高标签取权零。
\[
\begin{array}{c|rrrrrrrrrrrrrr}
 &u&X&Y'&w&S&E&T&\theta&A&b&k&\ell&h&\alpha\\\hline
 I &1&3&0&3&4&2&6&0&0&-3&0&0&-1&1\\
 II&1&2&0&2&3&2&4&0&0&-1&0&0&0&1\\
 III&2&3&1&4&5&4&6&0&0&0&0&0&0&2
\end{array}
\]
在 (2) 的首个支撑核查，先把 b 权改零。核查 w 项时将 w 取权
\(\deg K\)，再按 \(w/K\) 补回。其余单项在
\(\log_R Z\in[1/3,1/2]\) 和 \([1/2,2/3]\) 上的阶都是仿射函数，
故只需检验表中三个端点，各端点均按 X 的权归一。
算首式时，有时把 III 的 h 权放宽为 1，仍是上界。
若 \(Z/R^{1/3}\to\infty\) 且 \(Z/R^{2/3}\to0\)，
在放宽后的两段上，只有 I、II、III **同时**等重的项能保留；
脚本直接核对 I、II 的等重项与 II、III 的相同。
此说明不预设增长速度由单一幂给出。
当前全部符号核验见 [b_h_bell.py](b_h_bell.py)，依赖 b_growth.py、python-flint、SymPy。

## 2. \(Z/R^{1/3}\to\infty\) 的矛盾

为便于对 X 求导，在当下固定的 X 处引入比例变量 x'，
把 X 改成 \(Xx'\)，微分后令 \(x'=1\)；
下式临时把这个比例变量简写为 x。
用小写字母或大写希腊量表示下列归一极限：
\[
 U=u/Z,\quad a=\alpha/Z,\quad s=S/(XZ),\quad e=E/(\ell Z^2),
 \quad t=T/X^2,\quad H'=hX/(\ell Z^2),\quad b'=bX^2/(\ell Z^3).
\]
在本节 \(a H'=0\)，因为 \(\alpha h=\sigma\) 有界。
首势除以 \(\ell Z^3 X^3\) 后为
\[
 \begin{aligned}
 F={}&-5Ux^3e+s(15U^2x^2/2+H'x^3)-s^3/3\\
    &+t(5U^3x+3H'Ux^2+b'x^3+2se)
     +55U^3x^3/3+11H'Ux^4/2+11b'x^5/10 .
 \end{aligned}
\]
这表示 t 有界时可取五个偏导 \(F_U,F_x,F_s,F_e,F_t\)；
在 \(x=1\) 全部为零。另两个商条件为
\[
 \begin{aligned}
 E_0&=15U^2+15Ua+3H'+5a^2-sa=0,\\
 E_1&=5U^3+15U^2a/2+6UH'+5Ua^2+3b'+H'a+ea+a^3=0.
 \end{aligned}
\]
分别用 \(r_0+Hr_2/x,\ r_1-yr_2/x\) 除 \(-\ell XZ^2,-\ell Z^3\)；
两式含 \(r_2\) 的校正都趋零，因为 \(r_2=O(RK)\)。
这里 \(H,x,y\) 指 §1 而非比例 x。
脚本核对上述五个偏导和 \(E_0,E_1,aH'\)：
令 \(U,s,H',a,e\) 中任意一个为一的五个有理 Gröbner 基都是 \([1]\)。
这足够，因为它们对应权 \(1,1,2,1,2\)，
再取 \(b'\) 权三、t 权零，各式加权齐次；可在复数域归一。
而 Z 定义迫至少一个非零。

若 \(|T|\gg R^2\)，令 \(\mathcal T=|T|/R^2\)，
由 S,E 行分别得
\(E=O(Z^2/\mathcal T),\ S=O(R Z/\mathcal T)\)。
用 u 行除去 T 后得 \(15U^2+3H'=0\)，
\(E_0\) 与 \(aH'=0\) 迫 \(a=0\)，故 \(U\ne0\)。
由 \(E_1\) 得 \(b'=25U^3/3\)，T 行得
\[
                 \sigma T\sim-5\ell u^3 X/3 .
\]
此时仍需避免把求导后的低权误差乘一个可能更大的 T。
采用精确式，原 r 保留 w 并代回正规 S,E，记 \(H_s=\Phi_{tw}\)。
消去 θ 用 \(\theta=\theta_1-h\alpha/2\)，\(\theta_1\) 是零旗值。
有多项式
\[
 D_u=\frac{r_0+G_u+(u-2Ak)H_s}{\alpha},\
 D_x=\frac{r_1+G_X+A H_s}{\alpha},\
 D_y=\frac{r_2+G_{Y'}}{\alpha}.
\]
三个分子均严格整除；在首商式上 \(H_s=\alpha\Theta\)。
按上表取权，有
\(D_u\sim-15\ell u X,\ D_y=O(RZ)\)。
以 \(\partial_u+(H/x)\partial_{Y'}\) 取正规势的导数，
由平行式和 \(\sigma T\) 的首项得含 T 部
\[
   \alpha T\big[D_u-(u-2Ak)\Theta+(H/x)D_y\big]
                  \sim-5\ell u^2 X^3.
\]
不含 T 部由 F 的首式得 \((55/2)\ell u^2 X^3\)，
因为 \(s=e=0,\ H'=-5U^2\)。
其中 \(\Psi_{Y'}=O(R^2 K^2)\)，乘 \(H/x=O(Z/R)\)
仅为 \(o(Z^2 R^3)\)。两项不能抵消。

## 3. \(Z=O(R^{1/3})\) 且 \(T=O(R^2)\)

此时重定 \(Z^3=X\)，可任取复立方根。
仍按 §2 的比例记号，另取
\(d=w/X-(A-k)/2\)。
原 Y' 由首商行在极限给
\[
 3Y'=-3A^2\ell+6Ak\ell+4k^2\ell-4\ell Y_{28}+Y_{25}.
\]
用表 I 的单独最高权，并以
\(\theta=\theta_0+\ell C-\ell H'a/2\) 消去 θ 的极限。
设 \(D=d\) 暂作自由变量。\(Y'\) 行的首式为 \(-(6t+5)d=0\)，
w 行首式为 \(\Delta-3d^2=0\)。
它们也可由脚本的 \(\Psi+tG\) 直接复核；
对尚未代入极限值的 Y' 求偏导。
于是 \(d\ne0,\ t=-5/6\)。
其余五行对 U、x、s、e、t 分别求导，取 \(x=1\)。
由 w 行已为零，求 x 导数时可固定 \(d=w/X-(A-k)/2\)，
替换势为
\[
       F-Cx^2t+(2d^3-C+5aH'/8)x^4-aH't^2/2 .
\]
商条件为 \(E_0=0,\ E_1-2C+2aH'=0\)。
按前三个未知 U,s,e 的行和两商行等直接消去，得
\[
 U=s=0,\quad H'=-5a^2/3,\quad e=-a^2,\quad
 b'=20a^3/9,\quad C=5a^3/6,\quad 2d^3=-C/6 .
\]
脚本先证 \(U^2\) 在理想内，再加 \(U=0\) 验余式。
与 \(3C^2\ne16\Delta^3\) 冲突。

## 4. \(Z=|X|^{1/3}\) 同阶且 \(|T|\gg R^2\) 的尖端

仍用 \(Z^3=X\) 的定义。先由 S,E 行得 \(s=e=0\) 于归一极限。
Y' 行首式给 \(d=0\)。u 行和两商行给
\[
 H'=-5U^2,\quad 5a(a+3U)=0,\quad E_1-2C+2aH'=0 .
\]
此时不可径直设 \(aH'=0\)。由 T 行
\(\sigma T=O(R^2)\) 得 \(\sigma\to0\)，故该式确实成立，
且 \(a=0\)。
若 \(U\ne0\)，则 \(H'\ne0\) 使
\(\alpha T=O(R^{7/3})\)。
w 行的 \(T G_w\) 为 \(o(R^3)\)，
因此仍有 \(\Delta=0\)，矛盾。
于是 \(U=H'=0,\ b'=2C/3\)，
\[
        \sigma T/X^2\to-\ell C/3,\qquad
        \alpha T/X^3\to V:=-\Delta/C,\qquad
        hX/\ell\to H_*:=C^2/(3\Delta).                                (3)
\]
第二式由 w 行的
\(T G_w=\alpha T\Theta-\sigma T\partial_w dt\)，
\(J_w/X^3\to\ell\Delta\)，其余低于三次，且 \(\Theta\to\ell C\)。

**u,α 必有界。** 写 \(N=\max(1,|u|,|\alpha|)=o(R^{1/3})\)。
在 \(h,b=O(1/R),\ w=O(R), Y'=O(1)\) 下，
由支撑
\[
 Q=O(R^3 N),\quad P=O(R^2N^2),\quad
 J_u=O(R^3 N^2),\quad G_u=15\ell u^2 X+O(RN).
\]
于是 S,E 行给 \(S=o(R N),\ E=o(N^2)\)。
具体先用 E 行，\(S=o(R^{4/3})\) 故其平方已是 \(O(R^3)\)，
再用 S 行。精确恒等式中的
\(D_u=\ell X(-15u-5\alpha+O(1))+o(R N)\)，
\(D_y=O(RN)\)。结合 \(H=O(1)\)，
\(\Psi_u=O(R^3N^2)\)，
\(\Psi_{Y'}=O(R^4)\)，用 (3) 和 §2 的同一切方向得
\[
                   15u+5\alpha=O(1)+o(N).
\]
故若 N 发散，必有 \(u\asymp N\)，
那么 u 行仅 \(T G_u\) 达 \(|T|R N^2\) 量级，不可能。
以上的 \(G_u\) 界也可从末附的权读出，除 \(15\ell u^2 X\) 外，
其余含 \(u^2\) 的 X 同阶项还带 b。

**最终独立主元。** 现在 \(u,\alpha\) 有界，(3) 给 \(|T|\gtrsim R^3\)，
从而 \(S=O(1), E=O(1/R)\)。按权
\[
 (u,X,Y',w,S,E,T,b,h,\alpha)=(0,1,0,1,0,-1,3,-1,-1,0)
\]
取极限，X 归一为一，w 比取 \((A-k)/2\)。
由 §1 首商行取 Y'，以及 \(b X/\ell\to2C/3,\ hX/\ell\to H_*\)。
用 \(Y_{25},Y_{23}\) 表达式代入 Δ,C。
令
\[
 D_a=\lim D_u/(\ell X),\quad D_b=\lim D_x/\ell-A C,\quad
 G_a=\lim G_u/(\ell X),\quad J_b=\lim J_X/(\ell X^3).
\]
上式中余下 u,α 指原量的极限。
由 §2 的切导数及 (3) 得 \(D_a=0\)，由 u 行得 \(G_a=0\)。
再沿 \(\partial_X-(y/x)\partial_{Y'}\) 求导，
得 \(V D_b+J_b=0\)。这里 \(y=O(1/R)\)、
\(D_y=O(R)\)，
\(\Psi_X=J_X+o(R^3)\)，
\( (y/x)\Psi_{Y'}=O(R^2)\)。
程序从未清分母的原商和正规势检验
\[
 \begin{aligned}
 D_a&=-15u-5\alpha+\text{高部常数},\\
 J_b&=-C/3-(A-k)\Delta/2,\qquad
 \partial_{Y_{21}}G_a=-1/\ell,\\
 D_b+G_a/2&=6u^2+c_1u+c_0\qquad (D_a=0\text{ 解去 }\alpha).
 \end{aligned}
\]
第一式的常数及 \(c_1,c_0\) 均不读 \(Y_{21}\)。
故 \(6u^2+c_1u+c_0+J_b/V=0\) 只给至多两个 u。
最后 \(G_a=0\) 给至多两个 \(Y_{21}\)，一般上部可统一避开。
具体做法是关于 u 取这两个方程的结式；其关于 \(Y_{21}\)
的最高系数不为零。这个必要条件与 \(Y_{20}\) 及其以下项无关。

复核用 `python -B b_h_bell.py`，复用 `b_hzero.py` 与 `b_growth.py`。
变量名 `chi` 在最后剪切后是 h，`B` 是 \(B-\ell\)，`T29` 临时作 α，
该最低标签原来只给 u 梯度一个有界常数，脚本在正规势常数项中先扣去它，再以该字母表示独立 α。权次比较用精确整数，未使用浮点根估计。
[实跑输出](b-h-axis-replay.txt) 记录权表、整除、单位理想和独立主元校验。经典证明，非 Lean。
