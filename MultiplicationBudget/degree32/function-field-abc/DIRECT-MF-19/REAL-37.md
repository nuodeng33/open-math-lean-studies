# 有界参数族上的实 37 次投影与分支选择

[37 次定理](DEGREE-37.md) 是一般复纤维计数。
下面给出一组实参数，在这里**每一个**指定值都有实提升，且可预先选定分支。
不要求输出避开判别式。使用 [除法图](DIVISION.md) 的两次除法，它与
[J44AP §1](../J44AP/README.md) 的 \(L,D,W,Z\) 分别对应本处 \(e,W,V,Q\)。
沿用该文的高部双叶条件。这里研究的两个投影都保留全部十二项 R，和该文
固定 \(Y_7,\ldots,Y_{30}\) 的 22 次投影不同。

## 1. 实数结论

固定 \(q>0,a,b\)，取 \(K=q^2\)。给定目标 \(Y=S^2+R\bmod E\) 的
十二项 R 和 \(S_{14},\ldots,S_5,S_3\)，再给下列一项
\[
       S_2-aS_4\quad(i=2),\qquad S_1-bS_4\quad(i=1).
\]
设 \(\tau=R_{15}\ne0\)。在除法图 §2 消去 \(\eta,v,n\)，
得 \(uw=f(L),\ k=-f'(L)-\beta u-pw\)。写
\[
 \begin{aligned}
 p&=x-4a,\quad \beta=y-4b,\quad m=y-3b,\quad
 T=f''=12ab-3ay-3bx+z,\quad r=T/(p\beta),\\
 &p\beta\ne0,\qquad 0<r<2,\qquad r\ne1/2,\qquad
          \Delta=f'^2-2Tf<0 .                                  \tag{1}
 \end{aligned}
\]
\(\Delta\) 不读 L。设 \(D_i=S^\circ_i-S_i-\alpha_i(S^\circ_4-S_4)\)，
其中 \(\alpha_2=a,\alpha_1=b\)。它只读指定的差。
\(G=wF_6-uF_5\) 沿用除法图 (2)，表内的 \(A,B\) 仅为本页的常数。

| i | \(U,V\) | \(A,B\) | \(s,t\) | \(C\) | \(G_*\) |
|---|---|---|---|---|---|
| 2 | \(u,w\) | \(p,\beta\) | \(1,m\) | \(y(x-a)-z\) | \(G\) |
| 1 | \(w,u\) | \(\beta,p\) | \(-m,-1\) | \(-\beta\) | \(-G\) |

另要求所用一行的 \(stC\ne0\)。对每个 \(\sigma=\pm1\)，取平面坐标
\[
   (\xi,L)\in\mathbb R^2,\qquad U=\sigma A\exp(\xi),\qquad
                  V=f(L)/U,\qquad g=-P_0/(2k),                  \tag{2}
\]
其中 \(P_0=F_7|_{g=0}\)。两种 i 的同号平面给出同一组
\(\operatorname{sgn}(u/p)=\operatorname{sgn}(w/\beta)=\sigma\)，
但 \(\xi\) 的取向不同。

**定理。** \((\xi,L)\mapsto(D_i,G_*)\) 为固有映射，在上述开部的紧参数族上
一致固有。按所列取向，其 Brouwer 度为
\[
       \boxed{\quad-\operatorname{sgn}(t)\,
                 {\bf1}_{\sigma=-\operatorname{sgn}(ABC)}.\quad}  \tag{3}
\]
尤其在指定分支上 \(D_i=G=0\) 有解。用 \(-2uR_{15}/K\) 为主元
解 J 得到实有序 A 参数，全部 24 项同时满足，剩余三项有界，
界在指定数据与旗的任意合格紧集上一致。两个投影分别成立。
回读守卫为零时，由原图的多项式连续性得到完整目标在真门实像闭包中。
一般指定量有正则的真门提升，这里正则指该 24 项投影。

条件允许任给其余标签后选旗。取 \(a,b\) 同时充分大使
\(r\) 接近 \(3/4\)，再选 K 大。由除法图的 f，
\(\Delta=-KT^2/4+O(1)\)。
第二行无须对 \(y(x-a)-z\) 设限，第一行在 \(y=z=0\) 时不适用。
本定理不保证两行使用同一实逆，亦未判定余下三个坐标任意指定时的可解性。

## 2. 固有性

由 \(2Tf=f'^2-\Delta>0\)，两项 \(BU,AV\) 同号，
\((BU+AV)^2\ge4p\beta f>2Tf>f'^2\)。所以 (2) 全平面有定义，
\(\operatorname{sgn} k=-\operatorname{sgn}(p\beta)\sigma\)。
固定 \(D_i\) 的一个有界值，减去它并继续将差记作 \(D_i\)。
令 \(D_0=D_i|_{g=0}\)。消 g 后
\[
        \Pi=U^3(UP_0-kD_0)|_{V=f/U}=-U^3 kD_i .
\]
依 [次数表](DEGREE-37.md) 或下方直接符号检验，
\(\Pi\) 对 U 为六次，首项系数 C，常数项 \(As f^3\)。
因此 L 有界时逃不出任何紧参数族的统一界，且 U 也离零。

考察 \(L\to\pm\infty\)，令 \(l=\operatorname{sgn}L\)。给出
\(\Pi=0\) 的全部可能尺度，所有等价首项都允许参数趋向合格极限。

* \(|U|\asymp |L|^{1/2}\) 时，\(|V|\asymp|L|^{3/2}\)，
  \(g/L^2\to3/2\)。首式为 \(sV^2\sim-AL^3\)，并有
  \[
                   G_*\sim-7AV L^4/4.                          \tag{4}
  \]
* \(|U|\asymp |L|\) 时置 \(U/(AL)\to\theta\)，
  \(V/(BL)\to\psi=r/(2\theta)\)，\(d=\theta+\psi\)。
  先由 \(F_7=0\) 得
  \[
        g/L^2\to h=\frac{3d+4r}{2(d+r)},\qquad
        D_i/(AL^3)\to 1+2\theta h
            =\frac{N(\theta)}{2\theta(d+r)},\qquad
        N(\theta)=6\theta^3+2(1+4r)\theta^2+5r\theta+r .
  \]
  实数上 \(|d|\ge\sqrt{2r}>r\)，故分母非零。此时
  \[
              G_*/L^5\longrightarrow AB(\theta-\psi)h(h-3).     \tag{5}
  \]
  实根必有 \(\theta<0,\ h=-1/(2\theta)>0\)。
  在 \(\theta=-1/6,-\sqrt{r/2}\) 处 N 的值分别为
  \((1+14r)/36,\ 4\theta^2(1+2\theta)^2\)，严格为正。
  因此 (5) 非零。
* \(|U|\asymp |L|^2\) 时 V 有界，
  \(D_i/U=3L^2+(C/B)U+o(L^2)\)，
  \(U\sim-3B L^2/C\)，且
  \[
                          G_*\sim4t L U^3 .                    \tag{6}
  \]

三组的穷尽性可直接从六次式看出。第一、三组按相应幂缩放 U，
用 \(\Pi=-U^3kD_i\)，极限式分别有两个和一个非零单根。
中组将 \(U=AL\theta\) 代入 \(\Pi/L^7\)，极限为非零常数乘
\(\theta^2 N(\theta)\)。这是多项式恒等式，只需在 \(\theta>0\) 验证。
非零根按重数有三个。由多项式根的连续性，三组共六个，计入非实根。
(4)–(6) 表明 \(G_*\) 不可能有界，固有性得证。

## 3. 两段边界抵消

在 \((\xi,L)\) 上取充分大矩形，先定上下边，再把左右边推远。
左右边没有 \(D_i=0\)。在 \(L\) 符号为 l 的横边，按 \(G_*>0\)
的射线算绕数。沿 \(\xi\) 递增，每处从负到正的 \(D_i\) 过零
贡献 l，反向贡献 \(-l\)。这是因为正向边界的顶边向左。
不必假设横截，同一段上若所有零点的 \(G_*\) 都同号，
就用两端的 \(D_i\) 符号算净过零。

记 \(P=\operatorname{sgn} A,\ B'=\operatorname{sgn} B\)。

* 第一组在当前平面只出现在 \(l=-P\operatorname{sgn}s\)，
  从 \(sV^2+AL^3\) 读出的过零符号为 \(-\operatorname{sgn}s\)。
  (4) 给 \(G_*\) 符号 \(-PB'\sigma\)，故贡献
  \(P{\bf1}_{-PB'\sigma>0}\)。
* 中组只出现在 \(l=-\sigma\)。此时 \(\theta\) 从零的负侧向
  负无穷走，分母 \(2\theta(d+r)\) 为正。
  用上节两个负检验点切段，N 在零及两个检验点均为正，
  到负无穷为负。因 (5) 在每段的零点上符号一致，
  只有最左段有净过零。那里 \(\theta<\psi,\ 0<h<3\)，
  \(G_*\) 符号也是 \(-PB'\sigma\)，过零符号为 \(-Pl\)。
  贡献正好是 \(-P{\bf1}_{-PB'\sigma>0}\)。
* 第三组在且仅在 \(\sigma=-\operatorname{sgn}(ABC)\) 时出现，
  上下边各一次，过零符号均为 \(-\sigma P\)。
  由 (6) 可知 \(G_*>0\) 的恰是 \(l=\operatorname{sgn}(t)\sigma P\)
  的一边，贡献 \(-\operatorname{sgn}t\)。

这证明 (3)。在实开部上，一般数据的零点简单且原门守卫非零，
也可直接用 [37 次定理 §4](DEGREE-37.md) 的四个输出主元。
固有性和 k、u、w 的非消失保证还原后全部参数有界，
这里并不声称真门回读所用的守卫倒数始终一致有界。

[real_37.py](real_37.py) 从 [division.py](division.py) 重算三种尺度的
最高权项、两端系数和两个负检验点。运行
`python -B real_37.py`，依赖 python-flint 0.9.0。证明没有使用抽样根数或 Lean。
