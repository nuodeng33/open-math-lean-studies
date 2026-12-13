# J43/J44　同一剪切、两种互补方向与全局空球的二阶压力

**结论。** 在同一个可逆、保权的靶坐标里，三图的原始读出同时落成实仿射片。A 的每一片不动三个指定坐标；B/C 的每一片在另外四个坐标中的**每个差**都是二阶矩阵的秩至多一方向。这使得除了冻结的 11 个高槽，还有**两个共同活动方向可以从读出线性求逆中拿掉**，删列投影的最小奇异值仍至少 \(1/\sqrt3\)。这是对全部形状、退秩和实际逃逸极限的一致结论，不要求旗数非零或有界。被拿掉的目标值仍必须配平，不能由投影覆盖推出真像覆盖。

若有公共开缺口，则对每个充分小的 \(0<\epsilon<1/3\)，有一个全局正极值，全部实仿射片必须在此满足 §4 的定量法向条件。它检查的不只是当前接触平衡，还检查**近活跃片能否以足够的速度补上缺的法向**，不假设原图 proper、接触孤立、Hessian 可逆，或只靠选出的几个接触。仍未证明条件不可能，也未找到满足全称避球的反例。

## 1　剪切与真实仿射片

取 [J44P](../J44P/README.md) 的首一中心化完整有序式，\(E=\langle1,X,X^2,X^4\rangle\) 四槽自由，所有乘积均在原环做。令 \(Y=S^2+R,\ S=[\sqrt Y]_+,\ (x,y,z)=(S_{14},S_{13},S_{11}),\ \tau=R_{15}\)。保留
\(H=(Y_{21},\ldots,Y_{30},Y_{19})\)
为 11 个高数，等价于 \(S_{5..14},S_3\)（\(S_{15}=0\)）。其余坐标先取
\[
   (S_4,S_2,S_1,S_0),\quad R_{15},\ldots,R_5,\quad
                    \bar R_3=R_3-\tau S_4 .
\]
以上 R 范围从 15 至 5，含 11 个数。**两个图族需要同一剪切系数 1**。对剩下 16 个数还会施加 §2 的可逆线性换元（系数仅依赖 H），最后平移一次。

**A。** 沿 J44P §2，
\[
 \begin{split}
 M&=(T+\omega D)e+\gamma T+V,\qquad e=X^4+aX^2+bX,\quad V\in V_8,\\
 N&=qT+jD+n,\quad n\in E,\qquad Y=M^2-N^2+rT+sD\bmod E ,
 \end{split}
\]
其中 \(V_8\) 为次数至多八、缺七次；n 可取零常数。固定除 M 的四个 E 槽和两个读出外的原参数。\(F=2(M-S)\in V_8\)，因平方差至多 24 次、无 23 次。任动 \(M\mapsto M+m,\ m\in E\)，有
\[
    \delta S=m,\quad \delta R=Fm,\quad
    \delta\bar R_3=(Fm)_3-\tau m_4 .
\]
另可加 \(r'T+s'D\)。增量不动 H、\(\tau,R_{14},R_{13},R_{11}\)，六个方向独立。这是完整六维仿射片。

还有一条**纯 S 线**，不改任何剪切后的 R 坐标：
\[
 \boxed{\quad F(e+\gamma)-q^2 T-(2qj-q^2\omega)D=\tau X^3\bmod E .\quad}       \tag{1}
\]
确实 \(FM=N^2+R-rT-sD+F^2/4\bmod E\)。比较 24、22、21、19 槽得
\[
 (F_8,F_6,F_5,F_3)=q^2(1,x-2a,y-2b,z-2ay-2bx+6ab).
\]
从而 \(Fe-q^2 T\) 至多八次、缺七次。将 \(M=T(e+\gamma)+\omega De+V\) 代回，把 \(\omega D(Fe-q^2 T)\) 搬去右边，余下
\(T(F(e+\gamma)-q^2T-(2qj-q^2\omega)D-2qn)\)
的右端至多 16 次，15 槽恰是 \(\tau\)，其余平方与乘积都缺 15 次。因 T 无 11 槽，除 T 即得 (1)。故 \(m=e+\gamma\) 配上式中两个负读出就给该线。特别不除 q。

**B/C。** 采用 J44P §3 的共同 \(D=X^8+AX^6+BX^5+\chi X^3\bmod E\) 和无常数十二次 P。记 \(D\) 为实际八次式，保留 E 项。冻结形状、四元列 h，在 B 中也冻结第一个十二次因子的常数。按原有序式，剩余读出恰能加
\[
  2tDP+Z,\qquad
  \begin{cases}
  Z\in\langle P,D,PX^4,PX^2,PX\rangle &\text{B},\\
  Z\in\langle P,D,D^2,DX^4,DX^2,DX\rangle &\text{C}.
  \end{cases}                                                            \tag{2}
\]
B 的片维数为六，C 一般七（\(P\in DE+E\) 时六），照常保留退秩。令 \(a=A/2,b=B/2\)，由最高槽
\[
 \chi=10ab-2ay-2bx+2z/3,\quad
 (P_{10},P_9,P_7)=(x-a,y-b,2z/3-2ab),\qquad \kappa=\chi-2ab.
\]
记 \(G=[DP/S]_+\)。则
\[
     G=X^4+aX^2+bX+\text{常数},\quad
       2(DP-SG)_{15}=\kappa,\quad G^2=D-\kappa X^3\bmod E .
\]
前两式也可从 \(DP/\sqrt Y=\sqrt D+O(1)\) 看出：该差的负一次项为零，因为 \(Y/(DP^2)\) 从 1 开始，第一修正四阶且缺五阶。由 \(Z\) 至多 16 次、无 15 次，
\[
 \delta S=tG+Z_{16}/2,\qquad
 \delta R=2t(DP-SG)+Z-Z_{16}S-(tG+Z_{16}/2)^2,\qquad \delta\tau=t\kappa .
\]
所以 H 不动，剪切后唯一二次余项为 \(-t^2 D\bmod E\)，用 (2) 的 D 列吸收，余下全是仿射。若试 \(R_3-c\tau S_4\)，同一 D 列消去八次后还剩 \((1-c)\kappa t^2 X^3\)；要此项恒零须 \(c=1\)。未声称一切可能的非线性换元都唯一。

## 2　共同的两个四槽块

写 \(u=(S_4,S_2,S_1,\tau/2)\)，
\[
 v=(R_{12},xR_{12}-R_{10},yR_{12}-R_9,
            R_7-yR_{10}-xR_9+(2xy-z)R_{12}).
\]
按行排列成二阶矩阵，实际用
\[
 \Xi=\begin{pmatrix}u_1&u_2\\u_3&(u_4+yu_2+xu_3-zu_1/3)/4\end{pmatrix},
 \quad
 \Psi=\begin{pmatrix}4v_1&v_2+xv_1\\v_3+yv_1&v_4+zv_1/3\end{pmatrix}.
\]
另记 \(U=(R_{14},R_{13},R_{11})\)。最终使用
\[
             H\ ;\ (\Xi,\ U,\ \Psi,\ S_0,\ R_8,R_6,R_5,\bar R_3).
\]
**约定：括号内的 16 个坐标都减去仅保留 H 和首项时的同名值。** 这是只依赖 H 的平移，不影响片方向；使第三十次轴保持原状。整个换元及逆都是多项式，分别保留每槽权（\(S_i\) 权 \(16-i\)，\(R_i\) 权 \(32-i\)），故伸缩不变性仍成立。

以 \(\mathcal F\) 表示片的方向子空间。由 §1 立刻有
\[
 \boxed{
    \text{A: }\delta U=0 ;\qquad
    \text{B/C: }\delta\Xi=t\begin{pmatrix}1&a\\ b&ab\end{pmatrix}
           \ \Longrightarrow\ \det\delta\Xi=0 .
 }                                                                         \tag{3}
\]
B/C 右下角化为 \(ab\) 正是 \(\kappa/2=4ab-ay-bx+z/3\)。这是**同片任意两点的差**的定律，不是说两个不同片的接触点相减仍满足。

**十二次配对。** 用
\(B(u,v)=u_1v_4-u_2v_3-u_3v_2+u_4v_1=B(\Xi,\Psi)\)。
令 A 的 \(\kappa=0\)。A 的 (1) 与 B/C 的 t 方向，分别配 A 的 T 和 B/C 的 P 读出，有
\[
       \delta u=(1,a,b,\kappa/2),\qquad
       \delta'v=(1,a,b,2ab-\kappa/2),\quad \delta'u=0.
\]
故 \(B(\delta u,\delta'v)=0\)，两四元组的平均值正是一个秩一矩阵。更强地，用变换后**固定**的二形式
\(\Omega=\sum B_{ij}\,d\Xi_i\wedge d\Psi_j\)，则
\[
                       \operatorname{rank}(\Omega|_{\mathcal F})\le2.        \tag{4}
\]
B/C 因 \(\Xi\) 只动一维。A 的 \(m\in E\) 变动中，写 \((r,s,t)=(m_4,m_2,m_1)\)，有
\[
 \delta v=q^2(r,2ar-s,2br-t,6abr-2bs-2at).
\]
所以 \(B(\delta u,\delta'v)\) 在 m 与另一份 m' 间对称，\(\Omega\) 在这四列上为零。D 列也不改两块，补 T 列至多添秩二。

## 3　投影不会把任何读出方向压成零

取全部实际片的 \((P_F,b_F)\)，\(P_F\) 为正交投影到 \(\mathcal F\)，\(b_F\perp\mathcal F\) 为最近原点的截距；再取其实欧氏闭包。以下 F 表示完整仿射片 \(b_F+\mathcal F\)，含这些极限片。它们的并恰是变换后的联合像闭包 \(\mathcal C\)：输出收敛时截距有界、投影紧；反向用 \(b_{F_i}+P_{F_i}z\) 逼近。此处包括原门失守卫点（原门开源稠密），不把原参数或系数矩阵在无穷远形式代入后重算。取极限时 (3)–(4) 仍成立，因为可用 \(P_{F_i}v\) 逐向量逼近，取子列固定图标。

设 \(W\) 是 13 维线性空间，取全部高 H，再取以下真正的低二维平面：
\[
      v_\Xi=\begin{pmatrix}s&t\\-t&s\end{pmatrix},\qquad
      v_U=(s,t,0),\quad v_\Psi=v_{S_0}=v_{R_8,R_6,R_5,\bar R_3}=0 .
\]
可把 U 中的等距嵌入任意旋转。于是所有 F 同时满足
\[
 \boxed{\quad
     \|(1-P_F)v\|^2\ge\|v_H\|^2+\tfrac13\|v_{\rm low}\|^2\quad(v\in W).
       \quad}                                                             \tag{5}
\]
A 直接丢掉 U。B/C 在 \(\Xi\) 中只能选一个秩至多一矩阵；在其任一单位核向量上，差的模长为 \(\sqrt{s^2+t^2}\)，故其 Frobenius 范数至少这么大。整个低位平方范数是 \(3(s^2+t^2)\)。只用 (3) 这两种放宽条件时，常数 \(1/3\) 已最优，因为任意低向量至这两个放宽集的距离平方取小后，至多为
\(\min(\|v_U\|^2,\sigma_{\min}(v_\Xi)^2)\le \|v_{\rm low}\|^2/3\)；没有声称在真实片族上已取等。

(5) 等价地给 \(\|P_W|_{\mathcal F}\|\le\sqrt{2/3}\)（转置）。故删去 W，任一读出子空间投到同一个 14 维空间 \(W^\perp\)，最小奇异值至少 \(1/\sqrt3\)。将 F 精确写成
\[
 (\xi,\eta)=(a+z,c+Tz),\quad z\in B_F\subset W^\perp,\quad
                  a\perp B_F,\quad c\in W,\quad\|T\|\le\sqrt2 .
\]
这里 \(B_F\) 是投影后的方向；\(a,c\) 是同一个片在此规范的截距，T 延拓为在 \(B_F^\perp\) 上为零。记 \(P_B\) 为 \(B_F\) 的正交投影、\(h=\eta-c-TP_B\xi\)。则
\[
 d((\xi,\eta),F)^2=
 \|(1-P_B)\xi-a\|^2+\langle h,(1+TT^*)^{-1}h\rangle .                       \tag{6}
\]
这是对 z 配方；第二项介于 \(\|h\|^2/3\) 与 \(\|h\|^2\)。因而对同一靶验全体片的正间隙时，可以直接用两个残量平方和（半径至多差因子 \(\sqrt3\)）。这里 **\(h=0\) 那些条件没有消失**。尤其不能把 \(a\) 有界而 c 发散的片补进来。

(4) 还给一项与 (5) 不同的限制。令 J 为在 \((\Xi,\Psi)\) 八维块内代表 \(\Omega\) 的正交复结构，任取 J 不变的实 \(2r\) 维 L，则
\[
                       \operatorname{tr}(P_L P_F)\le r+1 .
\]
证明：给其余 19 维添一个正交副本，用互换并变一边符号延拓 J，使旧空间上的二形式不变。若 Q 是 \(\mathcal F\) 的正交标架，\([Q,JQ]\) 的 Gram 矩阵是对角块 I、非对角块 \(Q^*JQ\) 及其转置，后者秩至多二、范数至多一。故 \(P_F+JP_FJ^*\) 至多两个特征值超过 1，且不超过 2。压到 L 后的迹恰是左边两倍，得证。

## 4　正缺口必须有足够的近接触法向

在这些坐标中取所有实目标，不固定高位。若有公共开缺口，取其中任意点 \(p_*\)，对每个 \(0<\epsilon<\min(1/3,d(p_*,\mathcal C)^2/\|p_*\|^2)\) 有
\[
        \max_p\{d(p,\mathcal C)^2-\epsilon\|p\|^2\}>0                            \tag{7}
\]
正值由代入 \(p_*\) 得到。极大值对每个正 \(\epsilon\) 都存在：在 \(\|p\|=R\to\infty\) 时，沿 30 槽增大绝对值 \(R^{3/4}\)，再用权伸缩归一此槽，余槽权至少 3，均 \(O(R^{-1/8})\)。因剪切保留两条带号的 30 槽单位点，[J18](../J18/README.md) 给出其附近属于联合像。因此距离至多 \(R^{3/4}\)，(7) 的目标函数在无穷远趋于负无穷。正值反过来当然足以给共同开缺口。这一步不使用普通低切片补集有界的猜测。

取上述正极大点 p，\(\rho=d(p,\mathcal C)\)。对每个 F 记
\[
 n_F=(1-P_F)p-b_F,\quad
 \delta_F=\|n_F\|^2-\rho^2,\qquad b'_F=P_W(n_F-\epsilon p).
\]
这里 \(\delta_F=0\) 是活跃片。记 \(D_\epsilon\) 在 W 内高 11 维取 \(1-\epsilon\)，低二维取 \(1/3-\epsilon\)。则
\[
 \boxed{\quad \forall w\in W,\quad
             \inf_F\{\delta_F+2\langle b'_F,w\rangle\}
                  \le -\langle w,D_\epsilon w\rangle .\quad}                \tag{8}
\]
理由是对 \(p+w\) 取最近片，把到该片的距离平方**精确**展开，二阶项由 (5) 控制。不是对某组已知接触作展开。

等价地，对每个指定 \(b\in W\)，至多 **14** 个片及非负权重和 1 可做到
\[
     \sum_i\theta_i b'_{F_i}=b,\qquad
     \sum_i\theta_i\|n_{F_i}\|^2\le\rho^2+\langle b,D_\epsilon^{-1} b\rangle .    \tag{9}
\]
只问低二维投影时至多 **3** 个片，代价上界改成 \(\rho^2+\|b\|^2/(1/3-\epsilon)\)。片随 b 改变，不能拿一组活跃片代替全族。

证明 (9)：取 \((b'_F,\delta_F)\) 的凸包并加向上竖射线。此集合闭。确实按 Carathéodory 先限 15 项；若权重趋零，因 \(\|b'_F\|\le\sqrt{\delta_F+\rho^2}+\epsilon\|p\|\) 且加权总高度有界，其水平贡献趋零；高度可放入竖射线。其余项截距有界可抽收敛子列。若 \((b,\langle b,D_\epsilon^{-1}b\rangle)\) 不在其中，严格分离法向的高度系数不负；不可为零，否则沿该水平方向放大与 (8) 的负二次上界相悖。归一为 1 后，分离给 (8) 左边严格大于
\(\langle b,D_\epsilon^{-1}b\rangle+2\langle b,w\rangle\ge-\langle w,D_\epsilon w\rangle\)，亦矛盾。取 b 上的最低点，在支撑面内用 Carathéodory 只需 14 项，均可取原片（最低点不能用正竖移）。反过来 (9) 取 \(b=-D_\epsilon w\) 得 (8)。二维同证。

**近接触速度。** 若单位向量 \(v\in W\) 在所有活跃片上有 \(\langle b'_F,v\rangle\ge0\)，则对每个 \(t>0\)，在 \(p+tv\) 取最近片 \(F_t\)。它必在 p 处非活跃，且
\[
  -\langle b'_{F_t},v\rangle\ \ge\
        \frac{\delta_{F_t}}{2t}+\frac{ct}2\ \ge\ \sqrt{c\delta_{F_t}},
       \qquad c=\langle v,D_\epsilon v\rangle>0 .                            \tag{10}
\]
当 \(t\downarrow0\) 必有 \(\delta_{F_t}\to0\)，由距离的连续性及三角不等式即可。故若活跃投影的凸包不把 0 包在 W 内部，就必须有这种定量的非活跃逼近。特别地，若能证明全部近活跃投影到该凸包的距离为 \(o(\sqrt{\delta_F})\)，则凸包必须有内点 0，至少需 14 个投影。只在低二维上用时，可把 14 换为 3。**没有假设或者证明**此小 o 条件普遍成立。以上均是全体片的必要条件，考查某次形变未发现矛盾也不是开缺口证书。

## 附　[J44E](../J44E/README.md) 的直接连通障碍

此项不在 (7)–(10) 中重复计数。固定 J44E 的一般标签，留 \(s=R_3\)，在其三维底 \(X_0\) 上取
\[
              \Gamma=\{2uy=2wx=dH\}.
\]
本附录各字母回到 J44E。曲线与 tilt 和 s 都无关；它一般**整条光滑**。通用底上三对 \((u,y),(w,x),(d,H)\) 是独立坐标的一部分，见 J44E 的主元。三个乘积相等的两行降秩，至少须两对各自全零，余维至少四。因此投到一般冻结标签后无此点，其余用一般光滑性。这也排除了整条实际分支被忽略的奇异转接。

在 W 点 \(u=w=H=0\)，有 \(dxy\ne0\)（x 或 y 再为零也多一条件）。沿曲线写
\[
    (u,w)=\varrho(x,y),\quad H=2\varrho xy/d,\qquad
                 s^\dagger=s-\widetilde z/K^3+d/(K^3\varrho).
\]
取向沿 J44E，即先 \(\Lambda_t,D_1\) 后曲线。在 W，
\(\det\partial(\Lambda_t,D_1,\varrho)/\partial(u,w,H)=-d\)。
因此 \(s^\dagger\) 在**正向**局部参数的简单极项系数符号正是
\(-\operatorname{sgn}\det\partial(E_0,E_1,E_2,E_3,u,w,H)=\omega\)。
在其它点，J44E (6) 处处连续；即使轴上有例外，读出满足 J44E (2)，在允许全靶变化的实闭包中，一般 s 则有真实门。

所以任一分量上两个相邻的 W 同号，就使它们之间弧两端的极限异向，**整条一般 s 线**有 A 真逆；圆周仅一个 W 时也取它左右两侧。反过来若某一般 s 没有 A 逆，每个分量必须逐点交替符号，圆周净和为零，非紧线至多多出一个同号点。由上游 W 总和 \(\le-2-n_6\)，至少要 **\(2+n_6\) 个不同非紧分量**各多出一个负 W。这里 \(n_6\) 是 J44E §3 的六次实根数。没有假设无穷端 \(s^\dagger\) 必发散，也没仅从总和推出配对。

## 复验

~~~sh
python3 -B verify-shear.py
PYTHONPATH="$D/synthesis:$D/a_exchange/boundary_chart:$PYTHONPATH" python3 -B verify-shear.py --cross
~~~

使用 python-flint 0.9.0，D 为 [固定上游](https://github.com/nuodeng33/open-math-lean-studies/tree/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32)（若 boundary_chart 在外层按实际路径）。未特化核查剪切系数、两组配对、秩一与二形式消项、保角平面和 W 主元。另用 27 份精确有理原图输入逐项核查仿射运动、曲率余项和上游 27 槽，含 q 为零。一般图推导、极限与凸性、曲线光滑和符号论证为正文经典证明。§4 用到的带号轴内点和附录 W 定理分别沿用已有结果。
