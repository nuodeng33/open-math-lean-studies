# 第三旗尖端的三个残余角

接 [B-THETA-AXES §4](B-THETA-AXES.md)。这三种情况都满足
\(|h|\) 离零、\(b\to0\)，故 \(L\) 离零。主轴 X 是带符号的，
令
\[
 \epsilon=\alpha/X\to0,\quad \delta=X^3/\alpha^4\to0,\quad
 b=h\epsilon\,b_*,\qquad
 (u,X_{\rm var},Y,w,S',E',T)=(\alpha U,Xv,h\alpha^2d/X,
   \alpha^2 Z,X\alpha s,h\alpha^3e/X,\alpha^3 t).
\]
以 \(\alpha\) 本身作非零单位正是上页把 a 归一至 1。
\(b_*\) 有界，\(v=1,\ d\to1/12\)，
\(U,Z,t\to0\)，且 \((s,e)\) 趋 \((0,-1/2),(6,0),(5,0)\) 之一。
以下用原正规势除 \(h\alpha^7\)，仍先对七元求偏导。

**精确支撑。** 代入 \(1/\alpha=\epsilon^3\delta,\ 1/X=\epsilon^4\delta\)，
\(\theta=\theta_1-h\alpha/2\)，其中 \(\theta_1\) 有界。
[b_theta_weights.py](b_theta_weights.py) 中的 `scale</BT> 逐项检查
\(\epsilon,\delta\) 没有负次幂。其调用先移去 \(uY_3\) 一项，
它除后仅为 \(U Y_3\epsilon^{18}\delta^6/h\)，在下文均严格低阶。
其余量包括 \(b_*\) 只取有界极限。

## 1　s 趋 5 或 6

取 \(D=\max(|U|,\sqrt{|Z|},\sqrt{|t|},\sqrt{|e|},|\delta|^{1/4})\to0\)。
在这五个量上按 \(1,2,2,2,4\) 的权除去 D 的幂，变量仍用原名。
势除 \(D^4\) 后的极限为
\[
        sd f-6vdt(U^2+Z)+2set-t^2/2-L\delta s^3/(3h),\qquad
        f=7U^4-6U^2Z-3Z^2.
\]
e 行给 \(t=0\)，Z 行给 \(Z=-U^2\)，U 行给 \(40sd\,U^3=0\)，
故 \(U=Z=0\)。t,s 行又给 \(e=\delta=0\)，违反尺度定义。

## 2　e 趋 \(-1/2\)

现在取
\[
\begin{split}
 D=\max\big(&|U|,\sqrt{|Z|},|s|,|t|^{1/3},|\delta|,\ D_i\big),\\
 D_{\rm I}&=\max(|\epsilon\delta|^{1/3},|\epsilon^6\delta|^{1/4}),\\
 D_{\rm II}&=|\epsilon^5\delta|^{1/4}.
\end{split}
\]
均趋零。将 \(U,Z,s,t\) 分别除 \(D,D^2,D,D^3\) 取极限，重用其名称。
令
\[
 A=\lim\frac{L\delta}{hD},\qquad
 C=\begin{cases}\lim \epsilon\delta/D^3&\mathrm{I}\\0&\mathrm{II}\end{cases},
 \qquad
 E=\lim\frac{h^2\epsilon^k\delta}{D^4}\quad
 (k=6\text{ 于 I},\ k=5\text{ 于 II}).
\]
这里 A,C,E 全为本页局部符号，\(D>0\)，不涉及平方根的实分支。
势除 \(D^4\) 得
\[
\begin{aligned}
 F={}&ve f+2set
  +A(4U^3v^3/3+3s v^2(U^2+Z)+8Uv^3 Z+v^3t-s^3/3)\\
   &+C(-5U v^3e+11Av^5/10)
    +\begin{cases}E e^3/3&\mathrm{I},\\-3E v d e^2&\mathrm{II}.\end{cases}
\end{aligned}
\]
为避免假定各小量按固定幂收敛，取 \(|\delta|=D^\mu,|\epsilon|=D^\nu\)。
则 \(\mu\ge1,\nu\ge0\)，I 还有
\(\mu+\nu\ge3,\ \mu+6\nu\ge4\)，II 则 \(\mu+5\nu\ge4\)。
两个无界多边形的顶点分别为
\((1,2),(14/5,1/5),(4,0)\) 和 \((1,3/5),(4,0)\)。
每项的阶是这两个数的仿射函数，系数非负。
脚本在各顶点核得阶至少四，列出的首式以外各项均严格高于四，
唯一可能例外在 \((4,0)\) 且含 \(\epsilon\)。
对这种项，若 \(\mu\ge4\)，额外因子至少为一个正次的 \(\epsilon\)；
若 \(\mu<4\)，以从该顶点到相邻角的边估计，
因在相邻角严格高于四，可保留 \(|\epsilon|^c\) 的界（某个 \(c>0\)）。
故余项连同对归一七元的一阶导数都趋零。

若 II，d 行立即给 \(E=0\)。若 I 且 \(A\ne0\)，
则 \(|\delta|\asymp D,\ \epsilon=O(D^2)\)，也有 \(E=0\)。
所以 \(A\ne0\) 时可按 \(U,s,A\) 权一、Z 权二、\(t,C\) 权三令 \(A=1\)。
t 行给 \(s=1\)，对 \(v,U,Z,s,e\) 的五式在 \(v=1,e=-1/2,s=1\)
代入后关于 \(Z,U,t,C\) 生成单位理想，见 [精确计算](b_theta_critical.py)。

若 \(A=0\)，s、t 行给 \(t=s=0\)，Z 行给 \(Z=-U^2\)，
U、v 行给 \(40U^3-5C=10U^4-15CU=0\)。
于是 \(U=Z=C=0\)，e 行（I）或 d 行（II）给 \(E=0\)。
这又违反 D 的定义，故三个角均不可能。
这是经典证明，复核范围见[脚本记录](b-theta-replay.txt)。
