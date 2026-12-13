# J43/J44 终局断点：三图共用的八次规范、11 维余层和五元障碍

本页处理**同一个**首一中心化 32 次实目标 Y。不是额外局部案例，不把某个射影、某条判别式或某个参数盒当成全像。主结论是：

* 在共同有限 étale 一般开集上，A 和 B/C 都可以从同一个六参数八次式 H 开始，分别只走其上一个留数为零的**五维**面。A 另取一个三次式的正根和平方根符号；A 与 B/C 各只剩一个至多二次标量和五个实相容条件。
* 两条面在同一 H 处真的共用 11 维低层 \(\mathcal L_H\)，不要求十二次旗相同。B 的两个排序及 C 在这一层恰好是三个共过同一三维平面的六维仿射片，一般每两片只交在公共平面；三片方向合起来张成整层，商去公共平面后只有一条显式三方关系。A 是三自由方向加一个三元二次图。
* 这给**联合稠密或共同空纤维**的等价小变量检验。没有证明下面五个条件总能由某个形状同时达到；三个仿射片张成整层也并非其并覆盖整层。

已有 [上游 B/C 共同尾](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/bc-common-tail.md) 给两图共用的五元逆与二次式。这里不把其五元事实重报为新结论；重点是把 **A 一起纳入**，改用同一规范旗和同一低层，并保留三方的线性依赖。

## 1　规范旗与第一道影子

记 \(E=\langle1,X,X^2,X^4\rangle,\ E_+=\langle X^4,X^2,X\rangle,\ V_8=E^2=\langle1,X,\ldots,X^6,X^8\rangle\)，幂积空间均指线性张成。输出可模 E；**中间乘积不可模 E 做环运算**。留数 \(\operatorname{res}\) 指无穷远 Laurent 展开的 \(X^{-1}\) 系数，不取负号；\([\,]_{>0}\) 只取正幂多项式部。

取
\[
 H=X^8+A X^6+B X^5+c_4X^4+\chi X^3+c_2X^2+c_1 X,\quad
 L=X^4+kX^2+lX,\quad T=HL,\quad h=\operatorname{res}(H/L)=\chi-Al-Bk+2kl .
\]
\(\pi(F)=(F_6-AF_8,F_5-BF_8,F_3-\chi F_8)\) 用于 \(V_8\)。在原 8、12 次旗上 \(A,B,\chi\) 已定，\(k=T_{10}-A,l=T_9-B\)。原 12 次式减去原八次代表乘 L 余项在 \(V_8\)，因第七次槽恰消。改变代表加 \(U\in E_+\) 时，\(\pi(UL)\) 的矩阵为
\[
 \begin{pmatrix}k-A&1&0\\l-B&0&1\\-\chi&l&k\end{pmatrix},
 \qquad \det=-h .
\]
故 \(h\ne0\) 时有唯一零常数 H，使原十二次代表与 \(T=HL\) 之差在 \(\langle H,E\rangle\)。这是同一旗的换基，实际末八次因子仍可不同于 H。于是
\[
 \mathcal U=\langle E,H,T\rangle,\quad
 \mathcal U^2=\mathcal L_H+\langle T^2,HT\rangle \pmod E,\quad
 \mathcal L_H=(V_8+H V_8)/E .
\]
确因 \(E+L E+\langle H\rangle=V_8\)。\(\mathcal L_H\) 与 L 无关，等于模 E 后次数至多 16、第 15 槽零、且 \(\operatorname{res}(F/H)=0\) 的整层：除 H 后商在 \(V_8\)，余式无 7 槽，反向显然。其 11 维坐标为
\[
 D_F=[F/H]_{\ge0}\in V_8,\qquad t_F=\pi(F\bmod H)\in\mathbb R^3.                    \tag{1}
\]
当次数至多 24 时，先扣两项 \(\lambda T^2+\mu HT\) 再落入 (1)；两系数由 24 和 20 次槽唯一确定。

**一般性。** 下文可只在非零守卫上检验，不等于把实闭包的降秩或逃逸删掉。§5 说明量词。

## 2　A 的五元面

设 \(S=[\sqrt Y]_{\ge0}\)，首项为 \(X^{16}\)。在上述旗中，A 原式可逆地重写为
\[
 Y=(HJ+V+c)^2-(H(qL+j)+U)^2+H(rL+s)\pmod E,\quad
 J=(L+\omega)(e+\gamma),\quad e=X^4+\alpha X^2+\beta X ,
\]
\(V\in V_8,\ V(0)=0,\ U\in E_+\)。理由：把原十二次代表换成 T，增加的 H 倍改入 \(\omega\)，E 倍乘 e 落在 \(V_8\)；把 \(\omega\gamma H\) 也并入 \(V_8\)。半差和读出用同一换基，常数按原无常数半差规范。反向同样。半差变号在此无影响。

由半差平方至多 24 次且无 23 次，\(S-HJ\in V_8\)。这等价于
\[
             \boxed{\operatorname{res}(\sqrt Y/H)=0},\qquad
             J=[S/H]_{>0}\pmod{\mathbb R}.                                \tag{2}
\]
因 \(\sqrt Y-S\) 全是负幂，除 H 更低。令 \(x_0=S_{14}\)，第一式对 \(c_1\) 线性，斜率 \(2A-x_0\)（求导得 \(-\operatorname{res}(XS/H^2)\)）。避此零斜率，只剩五个实形状数 \(A,B,\chi,c_4,c_2\)。

**四次乘积。** 写 \(F=[S/H]_{>0},\ x=F_6/2,\ y=F_5/2,\ b=xy-F_3/2,\ D=F_4-x^2\)。设 \(k=x+p,\alpha=x-p,\ l=y+b/p,\beta=y-b/p\)。四次乘积的正次系数逐项比较给 \(z=p^2>0\) 的三次式
\[
 y z^3+(yD-F_1-x b)z^2-b(xD+y^2-F_2)z+b^3=0.
\]
两种 \(p=\pm\sqrt z\) 都保留。令 \(m=(D+z)/2,\ w=(2xm+y^2-b^2/z-F_2)/(2p)\)，即 \(\omega=m+w,\gamma=m-w\)。反向比较系数即充要。要求 \(yb\ne0\)；例如 \(yb<0\) 必有正根，但这还不是完整 A 测试。

**唯一二次标量。** 置 \(G=HJ,\ h_e=\operatorname{res}(H/e)\ne0\)。对实数 \(\lambda<0\) 先令
\[
 \mu=\frac{\operatorname{res}(Y/G)-\lambda\operatorname{res}(HL^2/J)}{h_e},
 \qquad V=\frac12\left[\frac{Y-G^2-\lambda T^2-\mu HT}{G}\right]_{>0}.
\]
由 \(\operatorname{res}(HL/J)=h_e\)（两个常数平移只改次数至多零且无负一次的修正），V 在 \(V_8\) 且 \(Y-(G+V)^2-\lambda T^2-\mu HT\) 次数至多 16、无 15 次。反向这些高行唯一恢复 \(\mu,V\)：除以 G，比正次和负一次，\(V^2/G\) 次数至多零且无负一次。落在 \(\mathcal L_H\) 还差
\[
                  \boxed{\operatorname{res}((Y-V^2)/H)=0}.                  \tag{3}
\]
V 仿射依赖 \(\lambda\)，故是至多二次，不把正 \(\lambda\) 或复根算成实电路。取 \(q=\sqrt{-\lambda},\ j=-\mu/(2q),\ d=j/q\)。

**最后五个条件。** 对
\[
 F_A=Y-(G+V)^2+H^2(qL+j)^2\in\mathcal L_H
\]
用 (1) 得 \(D_F,t_F\)。整套低读出恰为
\[
 F_A=2c(G+V)-2H(qL+j)U-U^2+H(rL+s)\pmod E .
\]
所以要 \(D_F\bmod(L+d)\) 的正次部分等于 \(2c(\omega-d)(e-L)\)。在 \(e\ne L,\ \omega\ne d\) 下这是三维向量在非零直线上，两个标量条件，并唯一给出 c。恢复
\(U=[(2cJ-D_F)/(L+d)]_{>0}/(2q)\in E_+\)，因首两多项式无缺一次项，商无三次。再验三个条件
\[
                       t_F=\pi(2cV-U^2).
\]
商的常数及余式常数用 r、s 吸收，因此确为充要。

## 3　B 两种次序与 C 的共同五元面

取
\[
 \boxed{\operatorname{res}(\sqrt Y/H^{3/2})=0},\qquad
 k=(Y_{30}-3A)/2,\quad l=(Y_{29}-3B)/2 .
\]
等价于 \(\deg(Y-H T^2)\le28,\ [X^{27}](Y-H T^2)=0\)，即
\(\chi=(5AB-A Y_{29}-B Y_{30})/2+Y_{27}/3-Y_{30}Y_{29}/6\)。自由五数是 \(A,B,c_4,c_2,c_1\)。和 (2) 是**不同**的面，即使 H 相同也不强迫 L 相同。

归零常数的三个因子统一写
\[
 R=H+W,\quad P_\pm=T+(a\pm q)H+V\pm U,\quad U,V,W\in E_+,\quad q>0 .
\]
B 的两种次序是末十二次取 \(P_+\) 或 \(P_-\)（若实际 q 为负则交换），C 的末因子取 R。原读出和因子常数使
\[
 Y-RP_+P_- \in\langle H,T,P_+P_-,P_+R,P_-R\rangle+F E_+\pmod E,
 \qquad F=P_+,P_-,R .                                                       \tag{4}
\]
**两向核查。** 在 B 中给三个因子加任意常数，三种二因子积的系数独立，单因子修正落在 \(\langle H,T,E\rangle\)，由末 \(P_\pm\) 的常数权和 R 的常数权补齐。C 中两十二次因子的常数也可独立：半差加常数引起的平方修正进 \(\langle R,E\rangle\)。C 的额外 \(RH\) 列由 \(R(P_+-P_-)=2R(qH+U)\) 吸收，反向也可取得；常数项和平均因子读出补齐 H、T。故没有固定某个八次常数后漏掉平方方向。

**统一高行。** 记 \(\lambda,\mu\) 为 (4) 沿 \(T^2,HT\) 的系数。以下仅用单次首一除法和留数：
\[
\begin{aligned}
 a&=\operatorname{res}(Y/T^2)/(2h),&
 W&=[Y/T^2-H-2aH/L]_{>0},\\
 R&=H+W,& F_1&=Y-R(T+aH)^2,\\
 K&=-\operatorname{res}(F_1/(HT))/h,&
 B_0&=\tfrac12[(F_1+K R H^2)/(HT)]_{>0},\\
 G_1&=Y-R((T+aH+B_0)^2-KH^2),&
 \sigma&=\operatorname{res}(W L^2/H)=\operatorname{res}(W L^2/R),\\
 m&=\operatorname{res}(G_1/(RH))/(2\sigma),&
 V&=B_0+mL,\quad\lambda=-2m,\\
 N_0&=m([WL^2/R]_{>0}+aL)-\tfrac12[G_1/(RH)]_{>0},&
 N&=N_0+nL,\quad \mu=2n.
\end{aligned}
\]
要求 \(h\sigma\ne0,\ K>0\)，取 \(q=\sqrt K,\ U=N/q\)。唯一二次式为
\[
              \boxed{\operatorname{res}(Y/H)=\operatorname{res}(W(V^2-N^2/K)/H)}.     \tag{5}
\]
右边的二次首项为 \(-\sigma/K\)。这与 (3) 比的是同一个左边。

**核对。** 将
\(Y=R((T+aH+V)^2-KH^2-2HN-N^2/K)+\lambda T^2+\mu HT+\mathcal L_H\)
顺次除 \(T^2, HT, RH\)。每一步取正次及负一次；次数至多零且无负一次的项均可丢弃。
* 第一步扣 H，剩 \(W+2a H/L\)；第二步扣除已定基点后，剩 \(2V-K R/L+\lambda L\)，故 \(B_0=V+\lambda L/2\)。
* 第三步剩 \(2m(WL^2/R+aL)-2N+\mu L\)，因 \(HL/R-L=-WL/R\) 次数至多零且无负一次。两种 \(\sigma\) 之差为 \(W^2L^2/(HR)\) 的留数，确为零。
* 反向保留正次及负一次分别把余差压到次数至多 24 无 23、至多 20 无 19、至多 16 无 15。最后按 H 取留数正是 (5)。所以没有隐藏更低的高位方程。

## 4　同余层中的三方关系

统一取
\[
 F_* = Y-R P_+P_- -\lambda P_+P_--(\mu-2a\lambda)P_-R\in\mathcal L_H .
\]
由 (4)，以下**三个**条件有一个成立便可（不是三者同时成立）：
\[
                 F_* \in \mathcal K+F E_+,\quad
 \mathcal K=\langle H,T,(P_+-P_-)R\rangle,\qquad F=P_+,P_-,R .              \tag{6}
\]
各项直接对 (1) 的同一 11 个坐标检验。设 \(z\) 为第三个公共列的系数。
* \(F=P_\varepsilon,\ \varepsilon=\pm1\)：置 \(D_0=L+a+\varepsilon q\)。取 \(z=[X^3](D_F\bmod D_0)/(2 q h)\)，因 \([X^3]((qR+U)\bmod D_0)=q h\)。令 \(B=D_F-2z(qR+U)\)。要求 \(B\bmod D_0\) 为常数（第三次已消，余两个条件），\(v=[B/D_0]_{>0}\)，并验
\(t_F=\pi(2zUW+(V+\varepsilon U)v)\) 三个条件。商常数与余式常数由 H、T 补齐。
* \(F=R\)：要求 \(\pi(D_F)=0\) 三个条件，取 \(z=[X^8]D_F/(2q),\ v=[D_F-2z(qR+U)]_{>0}\)。此时 \(v\in E_+\)。最后要求
\(t_F-\pi(W(2zU+v))\in\langle\pi(WL)\rangle\) 两个条件，因 v 还可沿 L 改变并由 T 补偿。方向非零，否则 \(WL\in\langle H,E\rangle\) 将给 \(\sigma=0\)。

**真实互补与其限制。** 三个六维片确共用 \(\mathcal K\)：H、T 首次数 8、12，第三列首次数 16。B 每片的三列由上述除法唯一识别；C 第三个方向因 \(\sigma\ne0\) 独立。在一般形状上，令
\[
 \Gamma:E_+\to\mathbb R^3,\quad u\mapsto\pi((U-qW)u),
 \qquad d_*=\Gamma^{-1}\pi(WL).
\]
要求 \(\det\Gamma\ne0,\ qd_*+L\ne0\)。则三个片在 \(\mathcal L_H/\mathcal K\) 中的九列**恰一条关系**，为
\[
             P_+d_*-P_-d_*-2R(qd_*+L)=0\pmod{\langle H,T,E\rangle}.
\]
确实，左边等于 \(2(U-qW)d_*-2RL\)。要见没有别的关系，先用 \((P_+-P_--2qR)E_+\) 张成全部三维纯余式（模 H、E）。再看 (1) 的商：H、T、第三个公共列与 \(R E_+\) 张成 \(\langle E,H\rangle\)，余下三维由 \(P_+ E_+\) 的 \(\pi(L E_+)\) 给出，行列式 \(-h\)。故总维数 11。因关系的三组分量全非零，任意两片恰相交在公共三维平面，而非一片包含另一片。

**不能由张成偷换并集。** 商掉 \(\mathcal K\)，任选坐标提升 \(F_*\leftrightarrow(v_+,v_-,v_R)\in E_+^3\)，所有提升只差
\(\tau(d_*,-d_*,-2(qd_*+L))\)。必须有**同一个实数** \(\tau\) 令其中两组同时为零，才有这组形状的 B 或 C。点对点让两组分别可消不够。一般形状的任一固定次序、乃至三者的并，都不能填满这八维商。若一球同时与两片共交线上同一点接触，则法向垂直三片，因而垂直整个 \(\mathcal L_H\)，不是断言任意接触都如此。

## 5　终局量词、降秩与复验

使用 [J41](../J41/README.md) 和 [J43](../J43/README.md) 的公共非空有限 étale 开集。可再剔除使上述守卫失效的源点的像闭包：各坏集在相应 27 维完整仿射源中是真代数子集，像的代数维数至多 26。这里 A 需 \(h,h_e,2A-S_{14},yb,q,\omega-j/q\) 非零及 (3) 的二次首项非零；B/C 需 \(h,\sigma,q\) 非零。三方关系另需 §4 的两项，不影响 (6)。还保留原门守卫。形状换元使用有理式，实际 A 可用有序 q（若负则同时反向半差），B/C 取两种符号，故这些排除能在原仿射源清分母；脚本以原参数核验非恒零性。平方根符号不能丢，B 只检一种次序不够。

严格地，任一上述候选都给完整原式表示，因此在并闭包内；在缩小的一般开集上，所有原逆也由候选取尽。故**一般靶上每点至少有一组成功**等价于联合稠密；一般靶上有一点所有测试失败等价于存在公共开缺口。寻反例时不能只选一个形状或一个方向，不能用不在上述开集中的奇异点判空。可选有理开集中的点再另验全原逆，或在实闭域用对有理数代数独立的目标。若在一般开集外直接做最近点，仍按 [J44P](../J44P/README.md) 的真实仿射片极限处理秩降和无穷逃逸，本页不把外推五元式当成那些分支的精确纤维。

~~~sh
python3 -B verify-flags.py
PYTHONPATH="$D/synthesis:$D/a_exchange/boundary_chart:$PYTHONPATH" python3 -B verify-flags.py --cross
~~~
D 为固定上游 ebd7f53001554bc0566b20fc881f3adabeaf2797 的 MultiplicationBudget/degree32。python-flint 0.9.0。脚本只作有理恒等式回代、守卫非恒零见证和低层秩校验，--cross 另从上游三个原图复算所有系数；参数恒等式和全局量词由上述经典推导证明，不把有限回代当成普遍证明。不是 Lean。

**剩余义务。** 现在要排除的是：同一个一般 Y 上，(2)–(3) 的每个真分支都通不过其五个相容条件，且 (5) 的每个真分支都无 (6) 的公共消元参数。或给一个严格满足该全称失败的目标。尚未判出哪一边成立。
