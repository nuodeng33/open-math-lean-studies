# q 旗占优且 \(|\beta|\) 两面有界时的物理无界端

取 B-ANGLE-ROWS 的前八行和 \(M_5=0\)，
仍用 \(M_5=C_6W_5-C_5W_6\)，并不把这个叉积当成充分条件。
对有界实目标，考虑逃逸列
\[
 |q|\to\infty,\qquad p=o(|q|^{2/3}),\qquad h\ne0,\quad
                      |\beta|=|pq/h|\asymp 1.                              \tag{1}
\]
只有 B-ANGLE-ESCAPE 的 51 个方向可能，其末行均不为零。特别在 pq 发散时这些方向也被排除。
物理有界时已由 B-ANGLE-Q 排除。本页处理无界。
文中尺度 \(\ll\) 表小 o。程序 b_angle_qout.py 用有理运算、
整数结式和实球核验，另见文末的模素数说明。

## 1　同一物理缩放与主面

先用 \(a^3=q/8\) 伸缩，在本页始终重用伸缩后的量，
故 \(q=8,\ h\to0,\ p=O(h)\)，且
\(A,k\to0,\ B\to2,\ l\to-3,\chi\to0\)，目标趋于单项式。
令 \(\theta_*\) 是使 \(\sigma=0\) 的 \(\theta\)，
则 \(\sigma=-2(\theta-\theta_*),\ \theta_*\to2,\ \theta_0\to-18\)。
用 B-SEVEN 七元，且作 B-ANGLES 剪切
\[
       X_0=v-(A-k)u,\qquad Y_0=d-(B-l)u.
\]
用 \(\Phi=(\theta-\theta_*)t^2+t g+\varphi\)，\(\varphi,g\) 不读 t。
条件有精确式
\[
        g=\sigma t,\qquad h\varphi_w+(\theta-\theta_0)g=0 .           \tag{2}
\]
第二式即第八行乘 t 并用 w 梯度。若
\(K\ge1,\ |u|\le K,\ |X_0|\le X,\ |Y_0|\le Y\)，
\(X\ge\max(1,|h|K),\ Y\ge K\)，则
\[
           |\theta|=O(1+\sqrt{|h|XY}).
                                                                    \tag{3}
\]
事实上 \(m(L)=-g_w=6X_0Y_0+6\theta u-3hu^2+\)
对 \(u,X_0,Y_0,\theta\) 的仿射式，系数有界。
将它代入 \(hm(L)-2(\theta-\theta_0)(\theta-\theta_*)=0\) 即得。

取
\[
 T=\max(1,|u|^{1/2},|X_0|^{1/3},|w|^{1/4},|s|^{1/5},|t|^{1/6},
          |Y_0|^{2/7},|e|^{2/11})
\]
并取 \(T\to\infty\)。以 \(\sqrt T\) 再作物理伸缩，量各除相应 T 幂后加撇。
\(\theta'=\theta/T^{9/2}\to0\)。令
\[
 \delta=T^{-3/2},\quad
 D=\max(\delta,|Y'_0|,|e'|),\quad
 A_0=\max(\delta^2,|h|/T,|X'_0|,|s'|).
\]

先按 B-ANGLE-OUT §§1–2 排除 \(Y'_0,e'\) 中有非零极限，
以及随后 \(X'_0,s'\) 中有非零极限的情形。这里的两处区别如下。

* 在 \(Y'_0,X'_0\) 均非零时，不用首项 \(\alpha^3\)。
  直接续用 B-ANGLE-OUT §1 以 \(z=e'/d',\lambda=(d')^2\)
  写出的六式，惟改取 \(v'=1\)（可作非零复伸缩）。
  t 行先把 \(\lambda\) 解成其余变量的多项式。
  程序 full_shape 在 \(u',z,w',s',t'\) 权 \(1,1,2,2,3\)
  中将六式乘遍单项式，使权至多 16，且按 \(2,2,4,5,6\) 计权模三余一。
  矩阵 \(1446\times854\) 在模 65521 上秩 849。
  取 \(s'\) 次数至少 8 或 z 次数至少 11 的列，
  有五个整数右零向量，补零即给整个有理右核的基。
  \(\lambda\) 的表示没有这些列，故属于行空间，矛盾。
  \(d'\) 或 \(v'\) 为零的奇部非零图仍用原页 §1。
* 现在 \(D\to0\)。若 \(X'_0,s'\) 的极限不全零，
  由 (3) 有 \(\theta'=o(D)\)。
  B-ANGLE-OUT §2 的特征零代数部分只剩
  \(v'=1,t'=2/3,\ u'=w'=s'=0,\ D\gg\delta,\ d'\asymp D,\ e'\ll D\)
  的例外。这里 \(d',v'\) 可用剪切前实际槽，
  因 \(B'=O(\delta),A'=o(1/T)\)。
  于是 \(m(L)'\sim6v'd'\)。由第八行和
  \(\theta_0',\theta_*'=O(\delta^3)\) 得
  \[
    |\alpha'|\gtrsim\min(D/\delta^3,\sqrt{D/|h'|})\to\infty.
  \]
  这里 \(\gtrsim\) 指有固定正常数下界，使用
  \(m(L)'=-(\theta'-\theta'_0)\alpha'\)。
  如 B-ANGLE-OUT §2，叉积的三次系数是 \(q'C_6-p'C_5\)，
  二次系数只为 \(O(D/T+\delta)\)，一次和常数为 \(O(D)\)。
  有 \((D/T+\delta)/|\alpha'|=o(\delta),\
  D/|\alpha'|^2=o(\delta)\)，所以 \(p'd'\sim q'v'\)。
  因 \(p'=o(1/T)\)，得 \(D\gg T^{-1/2}\)。
  在例外坐标里，\(\delta/D=o(D^2),\ \theta'/D=o(D^2)\)，
  其它高槽也比 \(D^2\) 严格小。
  精确令 \(v'=1\)，以 \(e'/d'\) 为最后坐标，
  对偶量的五个梯度除 \(d'\)，余二行原样。
  即 B-ANGLE-EVEN §7.2 中 \(U,R,\nabla(R+(e'/d')U)\) 的七行，
  扰动为 \(O(D^2)\)。由原五行可逆主元，
  \((u',w',s',t',e'/d')\) 离 \((0,0,0,2/3,0)\) 为 \(O(D^2)\)。
  但 R 在此值与梯度都零，而 d 行的三次奇项给
  \((d')^2(3C-zC_z)\)，此处 \(C=4/3,z=0\)。
  故该行除 \((d')^2\) 后趋于 4，矛盾。

所以 \(A_0,D\to0\)。

## 2　剩余偶面

这里要用剪切量，不能在 h 很小时把 A 或 k 当作 h 的同阶量。
由 (3) 有
\[
 \theta'=O(\delta^3+\sqrt{|h'|A_0D}).
\]
按 B-ANGLE-OUT §3 取首项，尺度是 \(A_0 D\)。
用剪切量后，所有七权项恰为 B-ANGLES 的七次势。
对于其余项，倒序阶的余类 2 来自 \(X'_0,s'\)，余类 3 来自 \(Y'_0,e'\)；
其次数分别记为 i,j。某个低项若含一个余类 3 而无余类 2，
其余物理阶至少为 6，故至多 \(O(T^{-3}D)\)。
单独一个余类 2 的低项余阶至少为 7；
两个余类 2 的余阶至少 5。没有这两类因子的低项余阶至少 9。
同一计数若含 \(\theta'\)，将它单独按余类 1 并用上式估计。
这些界由四倍的角权加 \(2i+3j+5\deg_{\theta}\) 为物理阶直接得到。
随角求导仍是系数估计。

若 \(D^2\gg A_0\)，或 \(D^2\asymp A_0\gg\delta^2\)，
原页 §3 三次奇部论证适用，均不可能。
若 \(D^2\ll A_0\)，则 \(A_0\gg\delta^2\)。
当 \(D\gg\delta\) 或 \(A_0\gg |h|/T\) 时，
有一侧的双线性列比其对应旗严格大，且
\(h',\theta'=o(A_0D)\)。按原页 §3 的核方向论证，
只可能 \(u'=w'=0\)。

若 \(D\asymp\delta,\ A_0\asymp |h|/T\) 或
\(D^2\asymp A_0\asymp\delta^2\) 且 \(|h|T^2\) 离零，
以 \(S=T^2\) 代入 B-END-INDEX §1。
该节用的 \(p_{\rm raw}=o(|q_{\rm raw}|^{2/3})\) 系数界在此仍适用；
所需仅是 \(\beta\) 有界和 \(|h|T^2\) 离零，使所有相应角有界。
若 \(u'\ne0\)，是 B-ANGLE-ESCAPE 的 51 个角之一，
故末行不零；但 \(M_5=0\) 本身尚允许这些角。

这一步若 \(|h|T^2\to\infty\) 则 \(d_*\to0\)，51 个方向也不可能出现。
\(u'=0,w'\ne0\) 按同一索引排除。
若 \(u'=w'=0,D^2\asymp A_0\asymp\delta^2,\ |h|T^2\asymp1\)，
因 \(t'\ne0\)，由该索引零角部分或直接用首势的四个角导数，
得 \(Y_0/T^2,e/T^4\to0\)。

**还剩 \(|h|T^2\to0,D\asymp\delta,A_0\asymp\delta^2\)。**
此时 (3) 和第八行给 \(\theta\to2,-18\) 两种可能。
B-ANGLE-Q §2 最后一图的取项保持不变，因 \(pT^2,hT^2\to0\)；
这里也可从 B-ANGLE-ESCAPE §1 直接看出，保留 \(q=8\) 后，
两双线性列改用 \((Y_0/(8T^2),e/(8T^4))\) 及
\((X_0,s/T^2)\) 仍是可逆的有界图。
若 \(u'\ne0\)，以它为单位，首势等于
\[
         8W^t(g+MU)-2(\psi+\tau L),\qquad \tau=0\text{ 或 }10 ,
\]
其中 \(U,W\) 是上述两列，\(\psi=256\Psi-L\)，
首势按权六齐次，故临界时首势本身也零。
若 \(D_M=\det M\ne0\)，则 \(\psi+\tau L\) 在
\(U=-M^{-1}g\) 的代入下值与两个角偏导均零。
程序 zero_flag 取 \(F=3D_M^3(\psi+\tau L)\) 消元。
F 与两个偏导分别对 b 消去的结式公因子只含
B-ANGLES §2 的三、六次因子，另在 \(\tau=10\) 时可有 \(z=-1\)；
反向对 z 消去只含相应的三、六次因子。
实配对只剩必有 \(D_M=0\) 的降秩角（程序另排除 \(z=-1\)）。
在降秩角 \(U_2=3z/8\)，而 \(\psi+\tau L\)
作为 \(U_1\) 的三次式须有重根，判别式在三次数域中非零。
若 \(u'=0,w'\ne0\)，复伸缩至 \(w'=1\)，M 奇异时不相容。
否则同一分子的最高加权项（z,b 权 2,3，总权 30）
在 \(z=1\) 是 b 的无重根式，亦矛盾。
若 \(u'=w'=0\)，以 \(t'=1\) 代入两种首式，依次由 s、d、e 行给
\(e/T^4,d/T^2,s/T^2\to0\)，t 行只留 \(\theta\to2\)。

至此除 51 个方向外，必有 \(|t|=T^6,\ |u|\ll T^2,\ |w|\ll T^4\)，且
\[
 X_T=\max(1,|h|T^2,|X_0|,|s|/T^2)\ll T^3,\qquad
 |Y_0|\ll T^2\sqrt{X_T},\qquad |e|\ll T^4\sqrt{X_T}.
                                                                    \tag{4}
\]
确实 \(A_0=X_T/T^3\)，用 \(D^2\ll A_0\) 或刚处理的等阶图。

## 3　t 主导后只需考虑两个方向

置
\[
  x=X_0+1,\quad y=Y_0,\quad a=w+u^2,\quad
  r=s-3ux-\tfrac32pu^2,\quad j=e-3uy-12u^2 .
\]
本节 a 是新坐标。取最小 \(R\ge\max(1,|u|,\sqrt{|a|})\) 使
\[
    X=\max(1,|h|R,|x|,|r|/R)\le R^{3/2},\qquad
    Y=\max(R,|y|,|j|/R)\le R\sqrt X.
\]
由 (4) 在 \(R=T^2\) 时 \(X\asymp X_T\)，
另两项 \(|y|,|j|/R\) 严格小于 \(R\sqrt X\)。
故可取 \(R\ll T^2\)。
若 R 有界，则 \(g=O(1)\)，\(\theta\to2\)，t 行与其余梯度行除 t 后给
B-ANGLE-Q §3 的 \(g=\nabla g=0\)。
程序 pole 在有理数上核验无解。

下面 R 发散。由 (3)，\(\theta=O(X\sqrt{Y/R})\)。
与 B-ANGLE-Q §3 相同，\(\varphi\) 对 \(j,r,a,x,y\) 的导数分别是
\(O(R^4X),O(R^4Y),O(R^3XY),O(R^5Y),O(R^5X)\)，
且 \(Y=O(R)\) 时 u 导数是 \(O(R^5X)\)。
具体说，七权项由 B-ANGLES 的主式给出，使用 \(h,p=O(X/R)\) 即可；
低项由 supports 按相同三个生成射线逐项核验。
剪切只降低物理权且不能把 33 降到 32，
\(s\) 的 \(u^2\) 修正还带 p。故按这两个支撑上界检查足够。
所以在梯度行除 t 后，都只需用 g 的首项。

为明确所用误差，g 的相关项可写为
\[
\begin{split}
 g={}&2rj+a(3hu^2-6xy-40u)-5(4p+h)u^4-5u^3(py+8x)\\
     &+240u^3+60u^2 y+5x^3-20x^2+22x-y^3-4\\
     &+(\theta-2)(10u^3-6ua)+\text{低项}.                         \tag{5}
\end{split}
\]
第一行来自七权，常系数的修正值取 B-ANGLE-Q 的极限；
这里 \(x=X_0+1,\ s\) 的平移正使 \(r,j\) 混合块分离。
低项在上述五个方向求导后分别为
\(o(RX),o(RY),o(XY),o(R^2Y),o(R^2X)\)，
另在 Y 与 R 同阶时 u 行为 \(o(R^2X)\)。
可按 supports 同一检查，把含一次 t 的项除 t。
带 \(\theta\) 的低项只有 \(t\theta x^2\) 在 x 行可能触及上界；
此时需 \(X\asymp R^{3/2},Y\asymp R\)，用 (3) 有
\(\theta=o(X)\)。其它可能触顶的低项均不含 \(\theta\)，
因此直接采用 q 物理极限的系数，误差趋零。
若 \(Y=O(R)\)，式 (5) 给 \(g=O(R^3 X)\)，
故 \(\theta-\theta_*=O(R^3 X/t)=o(X)\)。

由 r,j 行有 \(r=o(RX),\ j=o(RY)\)。
若 \(Y\gg R\)，则 \(X\to\infty,\ |x|\asymp X,\ |y|\asymp Y\)，
a 行中 \(xy\) 严格主导，矛盾。因此 \(Y=O(R)\)。
若 \(X\gg\max(1,|h|R)\)，则如 B-ANGLE-Q，依 a,y,u,x 行分别得到
\(y\ll R,\ a\ll R^2,\ u\ll R,\ X^2\ll R^3\)，违反最小性。
故 \(X=O(\max(1,|h|R))\)。
若 \(u=o(R)\)，当 X 有界时由 a,x,y,u 四行得
\(y=o(R),a=o(R^2)\)，矛盾。
若 X 发散，则须 \(|a|\asymp R^2\)，并由 x,y 行知
\(y=o(R),x=o(X)\)。该 w 主导情形留到 §5。

## 4　u 与 R 同阶

以 u 为单位，在本节重用
\[
  A=a/u^2,\quad X=x,\quad Y=y/u,\quad H=hu,\quad P=pu .
\]
若 H 无界，沿 (5) 的 a,x,y,u 行分别除适当尺度，
写 \(Z=\lim X/H,\ D=\lim P/H\)，得
\[
  6ZY=3,\quad 6AY=-40,\quad 6AZ+5D=0,\quad
  6A-10(8D+2)-15(DY+8Z)=0 .
\]
于是 \(D=4/Y^2\)，末式迫 \((Y+4)^2=0\)。
故 \(\beta\to2,\ w/u^2\to2/3,\ Y\to-4,\ Z\to-1/8\)。
但 \(\varphi_w/(hu^5)\to1/3\)，
而 (2) 的另一项除 \(h^2u^5\) 后因 \(\theta=o(H)\) 趋零，
矛盾。此常数亦由下面的 \(W_0\) 取 H 项验证。

若 H 有界，(5) 给出 \(g/u^3\) 的极限
\[
 G=3AH-6AXY-40A-5H-5PY-20P-40X-Y^3+60Y+240 .
\]
且
\[
 G_A=G_X=G_Y=0,\qquad 3G+H G_H+P G_P=0.                          \tag{6}
\]
若 \(H=0\)，则 \(P=0\)，由 B-ANGLE-Q §3 的四行直接排除；
故下设 H 非零。取 \(Z=A-1,\ B=t/u^3\)，
\(I=(Y/8,r_0),\ J'=(X-1,J)\)，其中 \(r_0=e/(8u^2),J=s/u\)，
仍用 B-SEVEN 未移的 s,e。
以下 \(\partial_A\) 及其它偏导均在先求导后代入 \(B=0\) 与
\(r_0=3Y/8+3/2,\ J=3P/2+3X\)，后二式来自 §3 的 r,j 行。
定义
\[
 f=H\widehat H+8P R_0+8(PI+J')^t g_0+8 I^t M J'-2\psi,
\]
右边 \(\widehat H,R_0,g_0,M,\psi\) 用 B-ANGLE-ESCAPE 的
\((Z,B)\) 角及 I。
这是 \(\varphi/u^6\) 的首式（写 B 是为了同时读得 \(\partial_B f=G\)）；
只用 B-ANGLE-ESCAPE 的余次估计，因为
\(\theta\to2,\ q=8,\ p=O(1/u)\)。
置
\[
 W_0=f_A,\qquad f_x=f_X+3 f_J,\qquad f_y=f_Y+3f_{r_0}/8 .
\]
由 (2) 得
\[
               H W_0+20G=0.                                        \tag{7}
\]

**保留第一非零的商尾。** 不能只用 \(\theta\to2\)，因为商尾首项会消掉。
先将 \(\alpha\) 当商定义中的独立变量。令
\(V=-\alpha/(2u)\)，则 \(B V\to-G/(2H)=W_0/40\)。
在 \(\alpha=0\) 处恰有
\[
          B W_5/u^3\longrightarrow f_x,\qquad
          B W_6/u^2\longrightarrow f_y .
\]
给出误差理由。令 \(L\) 为原四次旗，\(D_0=[Y_{\rm raw}/P_{\rm raw}^2]_{>0}\)，
\(M_*= [Y_{\rm raw}/P_{\rm raw}]_+-[Y_{\rm raw}/P_{\rm raw}^2]_+P_{\rm raw}\)。
此处 \(M_*\) 次数至多 11，其 11、10、9 次为
\(\sigma,m(X_{\rm raw}),m(X_{\rm raw}^2)+(A_{\rm flag}+k)\sigma\)。
扣 \(D_0\) 乘以 10、9 两槽后为 \(U''\)。
写 \(\Lambda=[X_{\rm raw}^{-4}]D_0L/P_{\rm raw}=-3u+O(1)\)。
该分式缺负二、三、五次。按 B-EIGHT 配对，记 \(x_0=X_{\rm raw}\)，有
\[
 \begin{split}
 W_6&=m(x_0 L)-\Lambda m(x_0)+O(\sigma),\\
 W_5&=m(x_0^2 L)-\Lambda m(x_0^2)+O(m(L))+O(u\sigma).
 \end{split}
\]
这是精确线性组合的量级写法。
七梯度行给 \(t m(D)=\partial_D\varphi\)
对各个七元的非常数方向 D 成立。乘 t 后上式两行主尺度为
\(u^5,u^6\)，误差严格较低，因为 \(t\sigma=g=O(u^3)\)，
\(t m(L)=O(u^4)\)。因而得到这两个极限，不需 t 的额外上界。

最后按 B-ANGLE-ESCAPE 的商展开，
\(W_5/u^3,W_6/u^2\) 对 V 在零处的导数依次趋于
\[
     8(-18-6Y/8+2r_0)=-120,\quad -18P-6(X-1)+2J+114=120-15P .
\]
这里可固定 \(\theta\) 独立变 V。余下 V 的二三次系数有界，
且 W6、W5 本身不读 t。代回实际 V，
用 \(C_6\to-3X,\ C_5/u\to-3Y\)，所以
\[
 X(f_x-3W_0)-Y(f_y+(120-15P)W_0/40)=0.                             \tag{8}
\]
由 \(G_X=0\) 先 \(A=-20/(3Y)\)，(6) 余三行对 \(P,X,H\)
行列式为 \(-600(Y+4)^2/Y\)。\(Y=-4\) 不相容。
解出后 (7),(8) 的两个分子互素，见程序 finite。
至此 u 方向不可能。

## 5　w 独大

在 §3 余情形中，\(|w|\asymp R^2,\ X\asymp |h|R\to\infty\)。
置 \(\rho=w^2/t\)，
\[
 K=\max(|h|^{-1},|u|,|y|,|x/h|,|\rho|,
              \sqrt{|s/h|},\sqrt{|e|}),\qquad D=|h|K .
\]
则 \(K=o(R),D\ge1\)，\(\theta=O(D)\)。
按 (5) 有 \(g=O(|w|KD)\)，所以 \(\theta-2=o(D)\)。
设
\[
      S=3hu^2-6xy-40u,\qquad J=hu+8x+py-20/3 .
\]
七行的 w 与 \(u,x,y\) 方向分别给
\[
 \begin{split}
 S+3\rho J&=o(KD),\\
 6hu-40+h\rho&=o(D),\qquad -6y+8\rho=o(K),\qquad -6x+p\rho=o(D).
 \end{split}                                                       \tag{9}
\]
具体地，t 系数用 (5)，对 w 求导后为 \(S+o(KD)\)；
对 \(u,x,y\) 求导再除 w 后，余下非 w 项分别是
\(O(K^2D/|w|),O(K^3/|w|),O(K^2D/|w|)\) 加相应低阶误差。
\(\varphi\) 对 w 至多三次，三次系数为 \(J+o(D)\)，
其中 \(hu+8X_0+pY_0-\theta\) 来自七权，常数项由 B-ANGLE-Q 的
\(8x-20/3\) 给出。对 \(u,x,y\) 取导分别为 \(h,8,p\)。
\(\varphi\) 中 w 次数至多二的部分，按 \(|w|/K^2\) 展开，
系数均为 \(O(K^6 D)\)；对 \(u,x,y\) 求导分别再除 \(K,D,K\)。
这可由 §3 的同一支撑界在 \(R=Y=K,X=D\) 处直接逐项用，
这里 \(|\rho|\le K\)，因此只留下三次系数。
再由 (2) 得 \(J=o(D)\)，因为第二项除 \(|h w^2|D\) 至多
\(O(K^2/|w|)\)。所以 \(S=o(KD)\)。

(9) 给
\[
 u=20/(3h)-\rho/6+o(K),\quad y=4\rho/3+o(K),\quad
 x=p\rho/6+o(D).
\]
于是
\[
 (h-16p)\rho=o(D),\qquad
 -400/(3h)+(h-16p)\rho^2/12=o(KD).
\]
故 \(D\to\infty\)。若 \(\rho=o(K)\)，则 \(u,y=o(K),x=o(D)\)。
此时 s,e 行除 t 还给 \(s=o(KD),e=o(K^2)\)：
三次 w 项不读 s,e，二次以下如上分别再除 \(KD,K^2\)，
得到的上界是 \(O(K|\rho|),O(D|\rho|)\)，
而 g 的相应两行主元为 2。于是 K 无一项取得最大，矛盾。
因此 \(|\rho|\asymp K,\ \beta\to1/2\)，
\(u\sim-\rho/6,\ y/u\to-8,\ X_0/(pu)\to-1\)。

**最后使用 M5。**
以 u 作单位，用 B-ANGLE-ESCAPE 的 q 主导记号
\[
 z=w/u^2,\quad b=t/u^3\sim-z^2/6,\quad d=-2/(hu)\to0,\quad
 v_*=(\theta-2)/(hu)\to0 .
\]
注意 \(|z|\to\infty\)。
令 \(U=(Y_0/(8u),e/(8u^2)),\ W=(X_0/(pu),s/(pu^2))\)。
由两双线性列的梯度差得
\[
        W-U=-\tfrac d\beta M^{-1}\nabla_U\psi+o(d).
\]
给出此处余项的统一性。未作 \(z,b\) 伸缩的势除 \(hu^7\)，
七权部分精确保留，六权分成 B-ANGLE-ESCAPE 的扰动和系数 \(o(d)\)，
更低部分系数也为 \(o(d)\)。其中 \(\theta-\theta_*\) 与
\(\theta-2\) 归一后相差 \(o(d)\)。
对两列的第一、第二坐标求导后，余项除 \(z^3,z^2\) 仍是 \(o(d)\)：
\(b^2\) 系数不读两列，\(bw\) 所对应的 bz 项不读第二坐标，
其余由权即得。M 各行除 \(z^3,z^2\) 后趋于
\(\left(\begin{smallmatrix}1&0\\-2&-1/3\end{smallmatrix}\right)\)，
故两列均趋于 \((-1,15/2)\)。
而 \(\psi_x/z^3\to-4,\ \psi_r/z^2=O(1)\)，
故 \(h_1=(M^{-1}\nabla\psi)_1\to-4,\ h_2=O(1)\)。

商上的大 z 不造成误差放大。改变 t 不影响 W6,W5；
把原 \(P\) 改成 \(P+cL\)，C 不变，\(W_6,W_5\) 同时减去 \(2c(C_6,C_5)\)，
所以 M5 恒定。确实原商改变的高项为
\(-c[Y_{\rm raw} L/P^2]_+\)，二次及更高次修正至多四次；
扣 \(U_{12}\) 后高项正给 \(-2c(D_0L-P)\)，
额外 \(-c\alpha(X_{\rm raw}^4+(A-k)X_{\rm raw}^2+(B-l)X_{\rm raw})L\)
的第 6、5 投影均零，负幂尾乘 L 至多三次。
故商可先把 \(z,b\) 设零。
用 B-ANGLE-ESCAPE (5) 除 d 的必要条件，
\(x_{\rm angle}\to-1,\ v_*\to0\)，其左侧趋于
\[
               5(-4)-216+768-4=528\ne0 .
\]
这排除了最后一支。

## 6　复验

运行 python -B b_angle_qout.py，另按 B-ANGLE-Q 复核物理有界部分。
单项式目标的模素数用途见 B-AXIS-REDUCTION。
