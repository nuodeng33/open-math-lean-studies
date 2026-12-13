# J43/J44：同靶 B/C 的 19 列读出与实闭包

这里压缩**完整目标**，不是再扩几个槽。只要 \(h\ne0\)，不除 \(\alpha,\sigma,Q_*\)，不要求 \(u,v\) 非零或 \(W\ne0\)。B 与 C 共用两个标量相容式和同一个 19 列无降秩的线性解；区别只在解上的低秩条件与一个至多二次的实数测试。给出精确的**有限形状关联闭包**，特别含常数、斜率和读出同时发散的极限。另用平方坐标处理 C 的有序十二次因子本身可能发散的情形。

这里不假设形状在目标有界时自动有界；还要分析旗和形状的无穷端。也没有略过 A 图而宣布联合结果。所有闭包都允许目标一起收敛，不意味着原目标上有有限实逆。

## 1　共同线性逆

沿 [J44V](../J44V/README.md) 的记号 \(E,E_+,E_2,H_b,L,J=L+c,H_0,h,\alpha,\mu,Q,Q_*\)。给实首一中心化 \(Y\) 及 \(A,B,c\)，令
\[
 W,v_P\in E_+,\quad H=H_0-W/3,\quad D_0=H+W,\quad P=HJ+v_P .
\]
\(D_0,P\) 是原八次与选定的十二次因子都减去常数。它们的非常数系数有限时，先不需要任何驻点假设：原前缀给
\(P_{10}=A+k,P_9=B+l,P_7=\chi+Al+Bk\)，最高输出给 \(k,l,\chi\)，而 [J44F](../J44F/README.md) 的行列式 \(-h\) 唯一恢复 \(H,c,v_P\)。读出不影响 \(Y\) 的 25 次以上及 23 次，照 J44V §3 比较 \(\operatorname{res}(Y/P^2)\) 与 \([Y/P^2]_{>0}\) 给 \(\alpha,D_0\)。这一比较也适用 \(\alpha=0\)，因为没有除它。

求模 E 的表示
\[
\begin{aligned}
 Y={}&D_0P^2+\Gamma P^2+
 P(\alpha D_0^2+D_0e_\perp+k_*D_0+X_*L+j)\\
 &+\beta_*D_0+r_\alpha D_0^2+D_0r_\perp+Z_*L,
\end{aligned}                                                        \tag{1}
\]
其中 \(X_*,Z_*\in E_+,\ e_\perp,r_\perp\in E_2,\ j\in E\)，其余是标量。把 \(\alpha\) 也算作线性列，19 个系数恒唯一。确实，含 P 的十二列除 P 后为 \(D_0^2,P,D_0E_2,V_8\)，其中 \(V_8=\langle D_0\rangle+LE_++E\) 是直和；其余七列先模 P，\(D_0^2\) 的 11 槽为 \(\operatorname{res}(D_0^2/P)=h\)，接着 \(D_0E_2\) 主元为 10、9，再用 \(V_8/E\)。所以线性解在可解处连续，对形状与目标的紧集有界。

**存在的充要条件恰为**
\[
                  Q(W)=Q_*,\qquad\operatorname{res}(YJ/P)=0.           \tag{2}
\]
为核查，把 \(F=[Y/P]_+-D_0P-\alpha D_0^2\)，多项式部含常数。按上述高行，\(F\) 次数至多 12，11 槽为零。扣去 \(\Gamma P\) 清 12 槽，扣 \(D_0e_\perp\) 清 10、9 槽，唯一可能缺的 7 槽是
\[
 \operatorname{res}(YJ/P^2)=\mu(L)+Q(W)/3.
\]
确因 \(\operatorname{res}(D_0^2J/P)=\operatorname{res}(D_0e_\perp J/P)=0\)，见 J44V (6) 的 \(dW=1\) 相同展开（这里直接用 \(D_0=H+W\)，无需把 1 当成允许的 W 方向）；末等式由 J44V (5) 对 s 微分。再由
\(r_\alpha=\operatorname{res}(Y/P)/h\)，将 \(G=(Y-r_\alpha D_0^2)\bmod P\) 降至 10 次，G 的 \(7-A\cdot9-B\cdot10\) 槽恰为 \(\operatorname{res}(YJ/P)\)。扣 \(D_0r_\perp\) 清 10、9 正好留下所需 \(V_8\)。低七列除 P 的商最多四次、无三次，所以不会影响上面高行的可解性。于是完整问题的这个区域只需九个实形状数 \((A,B,c,W,v_P)\)，先用两条公共相容式，再用下面的显式判据。

## 2　有限形状的真逆与全部实极限

写
\(b=(\alpha,e_\perp,X_*),\ r=(r_\alpha,r_\perp,Z_*)\in\mathbb R^6\)，\(j_+=j-j(0)\)。
对 (1) 的同一个解：

* B 有限式当且仅当有实 \(\zeta,d\) 使 \(X_*=\zeta W,\ r=d b\)。允许目标与形状同时逼近的关联闭包恰为
\[
       \operatorname{rank}[W,X_*,Z_*]\le1,\qquad
       \operatorname{rank}[b,r]\le1 .                                  \tag{3}
\]
* C 有限式当且仅当有实 \(\zeta,\zeta'\) 使 \(X_*=\zeta W,\ Z_*=\zeta' W\)，并且
\[
           j_+=(\Gamma-\zeta)(e_\perp+\zeta L)+\zeta(cW-v_P).             \tag{4}
\]
其关联闭包只把 \(Z_*=\zeta' W\) 换为 \(\operatorname{rank}[W,Z_*]\le1\)，仍要求 \(X_*=\zeta W\) 和 (4)。因四次系数给首一二次方程，有限形状下 \(\zeta\) 不会逃逸。

**推导。** 核心恒等式是
\[
                   D_0L=P-cD_0+WL+cW-v_P .
\]
把 \(D=D_0+\gamma,\ e=e_\perp+\zeta L\)。B 有序式为
\(D(P+d)(P+d+\alpha D_0+e+\tau)+V(P+d)+\beta_0 D\bmod E\)，其中 \(V\in E\)。代回得 \(\Gamma=\gamma+\zeta\)，正好前述 B 条件；任意 \(k_*,j,\beta_*\) 依次由 \(\tau,V,\beta_0\) 实现。这里 d 是 P 所选因子的完整常数，不是 J44D 的平移余数。
C 有序式为
\[
 D\{P(P+\alpha D_0+e+\tau)+\kappa D_0+V\}+\beta_0P\bmod E .
\]
令 \(P\) 为原平均因子加半差、再去常数；把半差常数的平移吸入 \(\kappa,V\)，改读 \(P\) 多出的 D 与 E 项也吸收于 \(V,E\)，反向同样。代入得 \(\Gamma=\gamma+\zeta,\ r_\alpha=\kappa,\ V=r_\perp+\zeta' L+V(0)\)，以及 (4)。任意 \(k_*,\beta_*,j(0)\) 依次由 \(\tau,V(0),\beta_0\) 实现。

**极限反向。** 固定 H、P、L 和 c，变 \(D_0=H+W\) 及 (1) 的系数来逼近，目标按 (1) 给。于是 \(A,B,\chi,h\) 不变，且得到的是原图有限式，不是只在复 Zariski 闭包内逼近。若 B 的 \(b\ne0\)，则 \(r=d b\)；唯一可能缺的是 \(W=0,\ X_*\ne0\)，取 \(W_\epsilon=\epsilon X_*,\ \zeta=1/\epsilon\)。若 \(b=0\)，取 \(b_\epsilon=\epsilon r,\ d=1/\epsilon\)，有 \(W\ne0\) 时用 (3) 取 \(\zeta\)，否则用 \(W_\epsilon=\epsilon Z_*,\ \zeta=1\)。C 只需在 \(W=0\) 时用 \(W_\epsilon=\epsilon Z_*,\ \zeta'=1/\epsilon\)，保留 \(\zeta\)，重新按公式给 \(X_*,j_+\)。所有目标都收敛到原 Y。真实门的额外一般守卫沿 J44V §5，在稠密源上再取逼近；未将关联闭包冒充逐点反解。

## 3　C 的有序因子本身退化：改保留平均与平方

现只固定有界的 D 和原平均十二次因子 M（含两者常数），不要求半差有界，也不需 \(h\ne0\)。保留原前缀 \(M_{11}=0,\ M_7=\chi+Al+Bk\)。设半差为 \(qD+U,\ U=zX^4+xX^2+yX\)，原式是
\[
 Y=D\{M^2-(qD+U)^2+\kappa D+V\}+\beta_0M\pmod E .
\]
在 \(V_8\) 中记 \(\pi_D(F)=(F_6-AF_8,F_5-BF_8,F_3-\chi F_8)\)，\(\operatorname{rep}\) 用 \(6,5,3\) 槽放回。令
\[
 r_0=\pi_D(M\bmod D),\quad K=q^2,\quad Z=qU,\quad
 B_0=\pi_D(U^2)=(2zx-Az^2,\ 2zy-Bz^2,\ 2xy-\chi z^2).
\]
这里 \(B_0\) 只在本节用作向量。将输出改写成
\[
 Y=D(M^2-K D^2-2DZ-\operatorname{rep}B_0+
                 \kappa'D+V')+\operatorname{rep}L_*\pmod E.            \tag{5}
\]
因为 \([M/D]_+\in E,\ M\bmod D\in V_8,\ U^2\in V_8\)，丢掉的 D 和 E 均被吸收。真有限式要求 \(L_*=\beta_0 r_0\)，K、Z、\(B_0\) 如上。

**闭包恰为** (5) 附加 \(\operatorname{rank}[r_0,L_*]\le1\)，以及以下并集：
1. \(K>0,\ K B_0=\pi_D(Z^2)\)。
2. \(K=0,\ Z=0,\ B_0=\pi_D(U^2)\) 有实解。若 \(B_0=(f,g,j_3)\)，这等价于 \(f=g=0\) 或下式有正根 \(w=z^2\)：
\[
 (2\chi-AB)w^2+(2j_3-Bf-Ag)w-fg=0 .
\]
3. \(K=0,\ Z\in\mathbb R X^2,\ g=0\)，或 \(K=0,\ Z\in\mathbb R X,\ f=0\)。
4. \(K=0,\ 2\chi=AB,\ Z\in\mathbb R(X^4+A X^2/2+B X/2)\)，\(B_0\) 任意。

**完备性与紧性。** 对有界 \(Y,D,M\)，所有 (5) 的读出数有界：24 槽定 K，除 D 后扣 \(M^2-KD^2\)，12、10、9 槽定 Z，余下用 8 槽和 \(\pi_D,E\) 定 \(\kappa',B_0,V'\)，余式定 \(L_*\)。故可以逐项取极限。当 \(q\to0,\ |U|\to\infty\)，沿子列令 \(U/|U|\to U_0\)，必有 \(\pi_D(U_0^2)=0\)，且 Z 沿 \(U_0\)。若 \(U_0\) 四次系数非零，则三项写开给第 4 类。否则只有两轴；沿 \(X^2\) 有 \(z=O(1/x)\)，再有 \(y=O(1/x)\)，所以 \(g\to0\)；另一轴同理。

**每一极限均能达到。** 对第 3 类的第一轴取 \(x=1/t,\ z=tf/2,\ y=tj_3/2\)，令 \(q=t Z_2\)；第二轴交换。第 4 类取
\[
 z=1/t,\quad x=(Az^2+f)/(2z),\quad y=(Bz^2+g)/(2z),\quad
 \chi_t=(2xy-j_3)/z^2,\qquad q=t Z_4 .
\]
因此 \(\chi_t\to AB/2\)，这里允许改变 D 的 3 槽，并相应改变 M 的 7 槽。若 \(r_0=0\)，可同时用 M 的 6、5、3 槽使 \(r_{0,t}=tL_*\)，取 \(\beta_0=1/t\)；若 \(r_0\ne0\) 则取固定比例。把输出按 (5) 定义，吸收项用自由读出回代。逼近改变平均因子的槽时，同样是关联闭包，不是固定形状截面的闭包。这一平方图处理了常规有序坐标会漏掉的 \(\alpha=-2q\to0,\ |U|\to\infty\) 分支，保留 D 与 M 才能直接使用。

## 4　复验

需 python-flint 0.9.0 与相邻 J44V/verify-saddle.py。D 为上游 ebd7f53001554bc0566b20fc881f3adabeaf2797 的 MultiplicationBudget/degree32。
~~~sh
python3 -B verify-joint-rank.py
PYTHONPATH="$D/synthesis:$D/a_exchange/boundary_chart:$PYTHONPATH" python3 -B verify-joint-rank.py --cross
~~~
程序检查 16 组精确有理旗（含 \(W=0,\alpha=0,u=0,l=0\)）的两条独立相容式、线性秩、两种回读以及 32 份原图全部 33 槽；平方退化提升用未特化系数复验。全称命题取决于上述经典推导，不是 Lean 或抽样推断。
