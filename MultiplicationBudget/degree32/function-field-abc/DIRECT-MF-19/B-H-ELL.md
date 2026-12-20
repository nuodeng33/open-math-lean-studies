# h→0，ℓ→0 时第二横向量次阶、第一横向量过大的单轴

接 [B-HZERO §2](B-HZERO.md)。用 [B-GROWTH](B-GROWTH.md) 的平移正规势 (4)，及 B-AXES 的剪切
\(X=v-(A-k)u,\ Y'=d-(B-\ell)u\)。目标、两旗、θ 有界，
\(h\to0,\ell\to0\)，\(p,q\) 离零，\(B\to q_*\ne0\)。
令 \(R=\max(|u|,|X|,|Y'|)\to\infty\)，\(W=\max(|w|,|S|,|E|)\)。
本页排除
\[
 W/R^2\to\infty,\quad |S|\asymp W,\quad w,E=o(W),\qquad
 \max(|X|,|Y'|)\asymp R .
\]
u 单独主导由 B-HZERO §2 排除。取满原图的商条件与七行。
下文大小均指模，必要时沿子列进行，适用于复数。

## 1　先控 α

第一商行是 \(\Phi_{tw}=c\sigma,\ c\sigma=\alpha(\theta-\theta_0)\)，
\(\alpha h=\sigma\)，此处混合导数用原 t、w 坐标。
于是
\[
 2XY'=h u^2+O(R+|\alpha|),\qquad G_w=O(1+|\alpha|+|u|).
\]
C 的梯度记成 \(3(H,-y,-x)\)，
\(H=hu+O(1),\ x=X+O(1),\ y=Y'+O(1)\)，
它平行商向量 \((r_0,r_1,r_2)\)，取 \((\bar3,5,6)\) 次序。
这里令 \(H=-m/3\)，这些表达在 \(h=0\) 也无分母；确实 \(2C=\Phi_{tw}\)，
而商比例向量为 \(-C_z\)，可由多项式恒等式延拓。
从 r 减去 w 项不影响平行。按 B-AXES 的原除法，
保留独立 α 后 r 关于 \((u,X,Y',\alpha,s_{\rm old},e_{\rm old})\)
权 \((1,1,1,1,2,2)\) 至多三次。α 三次系数为
\((2pq+h,q,p)\)；末两变量贡献为
\(-\alpha(qs_{\rm old}+pe_{\rm old},e_{\rm old},s_{\rm old})\)。
上述式子由 [b_hzero.py](b_hzero.py) 直接核对。

与 B-AXES-ENDS §1 的 (1) 完全相同，
\(T=O(W+(R^5+R|w|^2)/W), E=O(R^2)\)，且
\[
       S C_z+P_z=o(RW+R^4+|w|^2),\qquad z=(u,X,Y').
\]
该段至此仅用势的双权表，无 h 下界。若 \(W\gg R^3\)，
则 \(w^2\asymp RW\) 且只剩 X 主轴，
因 \(P_z=-3w^2 e_y+o(RW+|w|^2)\) 于此尺度。

若 \(|\alpha|\gg R\)，则 \(H=O(1)\)。
将 \(\bar3\) 行与 X、Y' 中主轴对应的法向分量配对，
首项给 \(\alpha qS\sim2pq\alpha^3\)。
确实比例系数 \(H/x\) 或 \(H/y\) 趋零，
且 \(E,ds,de=O(R^2)\)。所以 \(W\asymp|\alpha|^2\)。
若 X、Y' 两者同时首阶且 \(|\alpha|=O(R^2)\)，
则只能 \(|\alpha|\asymp R^2\)，于是 \(W\gg R^3\) 反而迫只剩 X 轴。
若 \(|\alpha|\gg R^2\)，则同样 \(W\gg R^3\)。因此总有一个单轴，且
\((r_1,r_2)/\alpha^3\to(q_*,-p_*)\)，与单轴不平行。
故 \(\alpha=O(R)\)。

## 2　只余一组尺度

现在 \(XY'=o(R^2)\)，故有一个单轴。
若 \(|u|\asymp R\) 且 \(w=O(R^2)\)，
用 w 行得 \(P_w=o(R^3)\)，而
\(P^{[5]}=Y'(7u^4-6u^2w-3w^2)+q u^3(4u^2-5w)\) 不读 X。
若 Y' 主轴，X 行先给 \(W=o(R^3)\)，再和 B-GROWTH §2
同用 Euler 得不可能。若 X 主轴，则 \(P_w\) 首项
\(-5qu^3\ne0\)。若 \(|w|\gg R^2\)，已知 X 主轴、\(w^2\sim-XS\)，
Y' 行决定 w，须另行排除 u 与 R 同阶的情形。
下段论证同时处理它。

设 \(U=1+|u|\)。取比例行 \(r_0+(H/x)r_2=0\)
或 \(r_0+(H/y)r_1=0\)，其中 H/R 趋零，给
\[
 |\alpha| W=O(U^2 R+R^2),\qquad
      |\alpha|=o(1+U^2/R).
\]
这是因为三行的无 α 三次项如 B-AXES §1，
\(18uXY'=O(U^3+RU)\)，
其余含 α 项除 \(\alpha S\) 外为 \(O(|\alpha|R^2)\)，可吸收。
又 \(E=O(R+U^2)\)：由 T 行、G 的 \(w=0\) 支撑
\(O(R^3+U^2 R^2)\) 和 \(G_w=O(U+|\alpha|)\) 即得。
故 \(\alpha E,\alpha de=o(U^3+R^2)\)。

在 X 主轴有
\(Y'=O(1)+o(U^2/R)\)。从 \(r_1-(y/x)r_2=0\) 得
\[
       5q u^3-3(B-\ell)X^2=o(U^3+R^2).
\]
其中 \(6u^2Y',6u^2X\) 两项相消至 \(O(U^2)\)，
\(\alpha S\) 乘 \(y/x\) 为小量。若 \(U\asymp R\)，
其它二次项仍为 \(o(U^3)\)，故本式也排除该情形。
于是 \(5u^3\sim3X^2\)，且 \(Y'=o(R^{1/3})\)。
在 Y' 主轴已排除了 \(U\asymp R\)。
若 \(U\gg\sqrt R\)，第一比例行给 \(\alpha q S\sim15pu^2Y'\)，
同时 \(r_2-(x/y)r_1=0\) 给
\(\alpha S=O(U^3+R^2)\)，不相容。
故 Y' 主轴 \(U=O(\sqrt R)\)。

两轴都已有 \(u^4=o(RW)\)，故 B-AXES-ENDS §1 的改进误差
给 \(S(-3Y',-3X)-(0,3w^2)=o(RW+|w|^2)\)。
这一步的 P、Q、J、T 估计全不需要 h 下界。
故只余 X 主轴，\(w^2\sim-XS\)。

## 3　末两行直接矛盾

令 \(L=R^{1/3}\)。此时
\(|X|=L^3,\ u\asymp L^2,\ Y'=O(L),\ |w|\gg L^{9/2}\)，
\(W\asymp |w|^2/L^3\)。
由 E、T 行和势的支撑
\[
 T=O(W),\qquad
 E=O(1+(L^9+L^2 |w|)/W)=o(L^3).
\]
确实 \(Q=O(R^4+R(u^4+|w|^2))\)，\(G|_{w=0}=O(L^9)\)。
[b_h_ell.py](b_h_ell.py) 对每个 w 系数按 \((u,X,Y')=(2,3,1)\)
读出最大权，给出
\[
 \begin{aligned}
 P_X&\sim6B X w,&
 J_X&\sim q w^3,& J_w&\sim3q Xw^2,\\
 P_w&=-6y w+3(B-\ell)X^2-5q u^3+o(L^6)
     =-6y w+o(L^6).
 \end{aligned}
\]
最后一式用精确 \(P_{ww}=2C_X=-6y\)，不可先丢掉 y 的有界平移。
其余项 \(TG_X,EQ_X=o(|w|^3)\)，
\(TG_w,EQ_w=o(R |w|^2)\)；
例如 \(G_X=O(L^6+L|w|)\)，
\(Q_X=O(L^8+L^4|w|+|w|^2)\)，\(Q_w=O(L^7+L^3|w|)\)。
X 行和 w 行分别给
\[
                 3yS\sim5B Xw,\qquad 2yS\sim B Xw ,
\]
不可能。证毕。
