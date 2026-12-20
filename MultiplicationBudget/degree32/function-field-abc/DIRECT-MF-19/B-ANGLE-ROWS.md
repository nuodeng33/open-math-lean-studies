# B 的第三旗无穷远，最后两行第一次不消的项

沿用 B-ANGLES 与 B-EIGHT。固定一般实目标，
\(X=S_{14},Y=S_{13},H=XY-4S_{11}/3,\ HY\ne0\)；下标 \(Y_i\) 仍指原目标标签。
取
\[
 C=\pi_D(D_0L-P),\quad W=\pi_D(U''),\quad
 M_5=C_6W_5-C_5W_6,\quad
 M_3=C_6(W_3-lW_6-kW_5)-(C_3-lC_6-kC_5)W_6 .
\]
七行按 B-SEVEN 的梯度次序，列次序为七元、\(\theta,A,B,\zeta\)。
余四行依次是 \({\cal Q}=hU''_7,\ W_6-\zeta C_6,\ W_5-\zeta C_5,\ W_3-\zeta C_3\)。
这里只算前十行在 B-ANGLES 十一条普通 \(\mathscr Q=0\) 壁附近，
\(\theta\to\pm\infty\) 且 \(p\) 有非零有限极限时对边界公式
\[
      \frac12\sum\operatorname{sgn}\det d(\text{前十行},|\theta|)
                 \operatorname{sgn}(W_3-\zeta C_3)                    \tag{1}
\]
的贡献。每个固定 \(p\) 符号合计为
\[
 \boxed{\operatorname{sgn}(pY)
     \begin{cases}1&HY>0,\\-2&HY<0.\end{cases}}
\]
两半轴相反，未在此计算其它边界。这不是完整 B 的度或存在性结论。

## 1　首角与消失

此处 \(u\) 为未缩放变量，\(x,y,r,j,z,b,V\) 是按 B-ANGLES 以这个 \(u\) 作比的角。
用 \(V=\theta/(hu)\)，故 \(\alpha=-2Vu+O(1)\)。
三向量用 \((6,5,3-l\cdot6-k\cdot5)\) 基。直接按商公式展开得
\[
 \frac{C}{-3u}=(px,qy,h(V-1))+O(1/u),\qquad
 \frac W{u^3}=(pF(x,r),qF(y,j),hE)+O(1/u),
\]
\[
\begin{split}
 F_0&=-8V^3+20V^2-18V+5,\quad F_1=-4V^2-6V+6z+6,\\
 F(x,r)&=F_0+F_1 x+2Vr,\\
 E&=-16V^3+34V^2+(6z-24)V-6z+5\\
 &\quad+\beta[-16V^3+20V^2(x+y+2)+2V(j+r)-24Vxy-36V(x+y+1)+18xy+15(x+y)+10].
\end{split}
\]
故 \(M_3/(-3u^4ph)\to L_3=xE-(V-1)F(x,r)\)。
普通角首式有 \(x=y,\ r=j\)，故 \(M_5/u^4\to0\)。
另在降秩角唯一实 \(\mathscr Q=0\) 壁上 \(r=j=3z/8,\ x\ne y\)，
\(M_5/(-3u^4pq)\to(x-y)(F_0+2Vr)\)，括号约 \(-172.91\)，故没有前十行端点。

## 2　反对称次项

在普通角，从 \(u\to\pm\infty\) 逼近固定角，
令 \(G_x,G_r\) 为在 \(x=y,r=j\) 处的势次项
\((\partial_x-\partial_y,\partial_r-\partial_j)[u^6]\Phi\)。
这里把原七元用 \(u\) 和相应角比写出，\(\theta=huV\)，
这些偏导固定 \(u,V\) 和其它角。由七行的这两组差及首式可逆矩阵 \(M\)，
\[
    pq\,u\binom{x-y}{r-j}\ \longrightarrow\ M^{-1}\binom{G_x}{G_r}.
\]
这不需要预先控制对称量收敛的速度。
令 \(C_*=[u^0](qC_6-pC_5),\ W_*=[u^2](qW_6-pW_5)\)，
均在 \(x=y,\ r=j\) 取值。设
\[
 {\cal L}(c,a,g_1,g_2)=(F_0+2Vr,-2Vx)M^{-1}(g_1,g_2)^t-xa-F(x,r)c/3.
\]
则
\[
  \frac{M_5}{-3u^3}\ \longrightarrow\
  {\cal L}(C_*,W_*,G_x,G_r)
     =A_*(qZ_6-pZ_7)+B_*\left(q^3+\frac{Yp^3}4-\frac{3Xp^2q}4\right)+C_{**}p^3 q,      \tag{2}
\]
\[
 Z_6=Y_{26}-7XY_{28}/4+35X^3/16-7Y^2/4,\qquad
 Z_7=Y_{25}-7YY_{28}/4+7X^2Y/16+15HX/8 .
\]
三个系数仅依赖角。给出 (2) 的复验细节。
记 \(T=(C_*,W_*,G_x,G_r)\)，\(\ell_m={\cal L}([m]T)\)，
取单项式的变量为 \(p,q,k,l,h,Y_{25},Y_{26},Y_{28}\)，备选常量 \(\alpha+2Vu\) 会消掉。
则
\[
 A_*=\ell_{qY_{26}},\quad
 B_*=\ell_{q^3}+63A_*/16,\quad
 C_{**}=\ell_{p^3q}+\ell_{hp^2}/\beta+3\ell_{q^3}/4+9(1-10/\beta)A_*/16 .
\]
在角上 \({\cal L}(T)=A_* I+\ell_{q^3}J+\ell_{p^3q}p^3q+\ell_{hp^2}hp^2\)，其中
\[
\begin{split}
 I={}&qY_{26}-pY_{25}+7Y_{28}(lp-kq)+140k^3q-28(k^2lp+l^2q)\\
     &+147k^2pq-21(klp^2+lq^2)+15hkp+30kp^2q,\qquad J=q^3+lp^3-3kp^2q.
\end{split}
\]
确实在 T 中减掉这四个单项式向量的对应倍数，剩项为
\((-3,F_1,-M_{11},-M_{21})\) 的倍数再加
\[
 kp\big[(0,-2hV^2,-hV M_{12},-hV M_{22})-(0,0,2h\partial_zP_*,2h\partial_bP_*)\big].
\]
首个方向由 \({\cal L}\) 消去。后一方向用
\((\partial_zP_*,\partial_bP_*)=-V(M_{12},M_{22})\) 也由 \({\cal L}\) 消去。
换回 \(k=X/4-3p/8,\ l=Y/4-3q/8,\ h=5pq/8-H/2\) 即 (2)。

**卷积。** 取倒序变量 \(v\)，以 \(\lambda=u v^4\) 为形式变量。
\(P/X_{\rm raw}^{12}\) 的倒序式中，一个 \(\lambda^i v^j\) 项对应实际倒序阶 \(4i+j\)，
一切 \(i,j\ge0\)，且无 \(j=1\)。
首项卷积在实际阶 n 只需余次 \(j\) 为 \(0,5,2,3\) 之一（按 n 模四）。
程序的第二遍对称卷积令 \(x=y,r=j\)，取
\(Q_{ab}=[\lambda^a v^b]\bar Y/\bar P\)，保留余次到七阶。由 \(\partial\Phi\) 的精确留数式得
\[
 G_x=p(Q_{57}+kQ_{55}+lQ_{54})-q(Q_{56}+kQ_{54}+lQ_{53}),\quad
 G_r=pQ_{47}-qQ_{46}.
\]
同样的七阶截断已足以按 B-EIGHT 逐项计算 \(C_*,W_*\)。

## 3　十一壁与定向

下表由 b_angle_rows.py 实球算术核验。每行依次为 \(\beta\) 的近似值、
\(\operatorname{sgn}(x,B_*,L_3)\) 和 \(\Delta K_+\)。
B-ANGLES 两侧的度数差保证十一候选值都对应真实零点；
每一项区间配对仅一个可能角。程序还直接核验 \(V\ne0\)、普通角雅可比非零，
以及沿该角 \(\mathscr Q_\beta\ne0\)，且
\(\Delta K_+=\kappa|_{T=+1}\operatorname{sgn}\mathscr Q_\beta\)。

| \(\beta\) | \(x\) | \(B_*\) | \(L_3\) | \(\Delta K_+\) |
|---:|:---:|:---:|:---:|---:|
|−9.9140|−|−|−|−1|
|−2.7354|−|−|−|−1|
|−0.1934|+|−|−|+1|
|0.008367|+|−|−|−1|
|0.58214|−|+|−|+1|
|1.33675|−|+|+|+1|
|1.47122|−|−|+|−1|
|1.54748|−|+|+|−1|
|2.44219|−|+|−|+1|
|10.9170|−|−|−|−1|
|11.5837|−|+|−|−1|

在每壁 \(R=pq=4\beta H/(5\beta-8)\) 固定非零。
以 \(p\) 为自变量，(2) 右边记为 \(m(p)\)。于是
\[
 p^3m(p)= B_*Yp^6/4+C_{**}Rp^5-(A_*Z_7+3B_*XR/4)p^4+A_*RZ_6p^2+B_*R^3 .
\]
对一般目标所有非零根简单，因为 \(A_*\ne0\)，可对 \(Y_{25}\) 作一般平移。
每一实根都给前十行在两端的各一实解析支。
确实用 \(1/|\theta|\) 为小量，在固定符号下前七行先解角，
再由 \({\cal Q}/\theta^2\) 解 \(\beta\)，接着由 \(M_5/(-3u^3)\) 解 p，
最后由 \(\zeta=W_6/C_6\) 恢复比例。
这里 (2) 的除法解析，因对每一邻近参数首角恒满足 \(x=y,r=j\)。
反向每条满足本页条件的支也必须满足此极限。

最后核对 (1) 的符号。以 \((p,\beta)\) 代替 \((A,B)\) 的坐标行列式号为
\(-\operatorname{sgn}(pH)\)。消去第十一列的 \(\zeta\)，在第九行取主元
\(-C_6\)，余子式同号，第十行变为 \(M_5/C_6\)，而末行取值为 \(M_3/C_6\)。
前七行消去后，余下三列按 \(\theta,p,\beta\) 排列，三行为
\({\cal Q},M_5,|\theta|\)，行列式号为
\(-\operatorname{sgn}(T\mathscr Q_\beta\partial_p M_5)\)，
此处 \(\partial_p\) 已沿 \({\cal Q}=0\)。
因此两端在单根处相加得
\[
 \Delta K_+\operatorname{sgn}(pHh x L_3 m'(p)).
\]
每个 p 半轴上 \(\sum\operatorname{sgn}m'(p)\) 是
\(\operatorname{sgn}(B_*Y)\mathbf1_{RY<0}\)，仅由两端值决定。
由 \(\operatorname{sgn}(Hh)=\operatorname{sgn}(5\beta-8)\) 及表格求和，得开头盒式。

复核用 `python -B b_angle_rows.py`，见[精确计算记录](b-angles-ordered.txt)。经典证明，未做 Lean 形式化。
