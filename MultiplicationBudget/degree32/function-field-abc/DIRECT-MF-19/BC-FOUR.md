# 固定十一个高参数后的四次槽，B 与 C 的两个实穿越值

写 \(Y=X^{32}+\sum_{i=0}^{30}Y_i X^i\)，\(S=[\sqrt Y]_+\)，
\(\tau=(Y-S^2)_{15}\)，\(x=S_{14},y=S_{13},z=S_{11}\)。
固定任意三个实斜率 \(\alpha,\beta,\delta\)，可全取零。置
\[
 G=(S_{14},\ldots,S_5,S_3),\qquad
 S_4=t,\qquad (S_2,S_1,\tau)=b+t(\alpha,\beta,\delta),\quad b\in\mathbb R^3 .
                                                               \tag{1}
\]
一般性指删去真代数闭集，可依赖预取的斜率。

**结论。** 每个一般实 \(G\) 满足以下两条。

* 每个一般实 b 至少有两个互异的有限 t。每个 t 可选择 B、C 中的一张图，
  使 **\(Y_{16}\) 和 \(Y_{14},\ldots,Y_0\) 同时任意指定**的全部目标都在该图实像的欧氏闭包内。
  在一般 \(Y_{16}\) 和一般低部上，沿 (1) 在该 t 紧邻的两侧每点都有该图的正则真逆。
* 对任意 b，至少有一个这样的闭包值 t，且可取
  \(|t|\le C_G(1+\|b\|)\)。此条不要求不同的穿越值在极限中仍可分开。

\(Y_{30},\ldots,Y_{17},Y_{15}\) 由 \(G,b,t\) 确定，因 \(S_{15}=0\)，
\(Y_{15}\) 不读 \(S_0\)。模掉 \(E=\langle1,X,X^2,X^4\rangle\) 后，
\(Y_{14},\ldots,Y_0\) 剩十一槽。闭包取完整目标空间，四个 E 槽由末读出补回。
本页只在 (1) 上选出穿越值，尚不能预定任意 \(S_4\)。

斜率也可预取为 \(x,y,z\) 的有理函数，只需 §3 所用
\((x-4\alpha)(y-4\beta)\) 不恒为零。特别取
\((\alpha,\beta,\delta)=(-x,-y,4xy-2z)\) 时，
\(Y_{18},Y_{17},Y_{15}\) 的 t 系数依次为
\(2(\alpha+x),2(\beta+y),\delta+2(z+y\alpha+x\beta)\)，均为零。
要沿直线保持 \(Y_{16}\) 不变，配套取
\(S_0(t)=S_0(0)+(x^2-S_{12})t\)，因为 \(Y_{16}\) 的变动是
\(2(S_0(t)-S_0(0))+2(x\alpha+S_{12})t\)。
其余至少十五次的槽中仅 \(Y_{20}\) 变动，增量恰为 \(2t\)。
更低的普通槽可全部保持原值，由余式 \(Y-S^2\) 逐项补偿。
于是对一般 \(Y_{30..21},Y_{19}\) 和任意 \(Y_{18},Y_{17},Y_{15}\)，
可只选一个普通 \(Y_{20}\)（一般时至少两个），同时允许上述所有自由低槽。

## 1. 两种真门穿越的方程

沿 [J44BC §§1,5](../J44BC/README.md)、[J44BF §§1,4](../J44BF/README.md)
和 [J44BG §§1,4,5](../J44BG/README.md) 取实旗 \(A,B\)。
简记 \(D,j=j^\circ,\ \mathbf m=\mathbf m^\beta,\ R=R^\circ/h^2\)，其中
\(\mathbf m^\beta\) 上标是旧名。具体取
\[
 k=x-3A/2,\quad l=y-3B/2,\quad
 \chi=5AB/2-Ay-Bx+2z/3,\quad \mathbf a=(u,v)=(2x-4A,2y-4B),
\]
\[
 H=xy-4z/3,\quad h=\chi-Al-Bk+2kl=5uv/8-H/2,\quad \Lambda=2uv-h .
\]
令 \(L=X^4+kX^2+lX,\ H_b=X^8+AX^6+BX^5+\chi X^3\bmod E\)，常数为零，
依次补 \(4,2,1\) 槽使 \(\mathcal D=Y-H_b^3L^2\) 次数至多 24。
写 \(\operatorname{res}\) 为负一次系数，\(\mathbf r(f)=(\operatorname{res} X^i f)_{i=1,2}\)，则
\[
\begin{split}
 p&=\mathcal D_{23}/3,\quad n=\operatorname{res}Y/(H_b^2 L),\quad D=-3p^2/4-hn,\\
 \mathbf m&=\mathbf r(Y/(H_b^2 L))+\frac p{2h}\mathbf r(Y/(H_b^2 L^2))
                +\frac nh\left(\mathbf r(H_b/L)+\frac{5p}{6h}\mathbf a\right),\\
 j&=2h\det(\mathbf a,\mathbf m),\qquad
 R=\operatorname{res}Y/H_b^2-2p\mathcal D_{24}+p^3/h^2+2pn/h .
\end{split}                                                       \tag{2}
\]
在 \(h\ne0\) 上，所需两组条件统一为
\[
      D=0,\qquad \mathbf m=w\mathbf a,\qquad R=d w,\qquad
      d=\begin{cases}\Lambda&\mathrm B,\\0&\mathrm C.\end{cases}    \tag{3}
\]
确实旧文在 \(D=j=0\) 处用 \(\bar N_0=-\mathbf m/2\)，故其平行系数为 \(-w/2\)。
B 是 BG 的位移高度，C 是 BF 的原位高度。前者无 \(\gamma=uv/h\) 的大小限制，
后者需要 \(0<\gamma<2,\ \gamma\ne1/2\)。一般性守卫见 §3。
BG 在位移面处对任意十一低槽给出 B 闭包，两侧给有序正则 B 逆。
BF 在原位面处对任意十一低槽给出 C 闭包，在中槽避开其 (14)
且 \(\operatorname{res}Y/H_{\rm BF}\ne0\) 时，两侧给正则 C 逆。
这里 \(H_{\rm BF}\) 为 BF 的八次中心，两个低部例外均可用 \(Y_7\) 避开。
真门分别沿 BG (6) 和 BF (5) 回读，面上不把发散参数算作有限逆。

## 2. 沿四次槽消元并拼接两条尾

式 (2) 全不读 \(Y_{16}\)，也不读 \(Y_{14}\) 以下含 14 的各槽。
固定 G 后，D 不读 (1) 的后三个截距和 t，且 \(D_{S_3}=-2h\)。
由 Laurent 展开，\(\mathbf m,R\) 对独立槽的斜率为
\[
\begin{array}{c|rrrr}
 & S_4 & S_2&S_1&\tau\\ \hline
 m_1&-A&2&0&0\\
 m_2&-B&0&2&0\\
 R&2AB-2z/3&v&u&1
\end{array}                                                        \tag{4}
\]
以下未加 t 的量取在 \(t=0\)。记
\[
 \mathbf P=(A-2\alpha,B-2\beta),\quad
 s=2AB-2z/3+v\alpha+u\beta+\delta,\quad \Delta=\det(\mathbf P,\mathbf a).
\]
于是 (3) 用 \(\mathbf m-t\mathbf P,\ R+ts\) 代入。
若 \(\Delta\ne0\)，则 \(t=-j/(2h\Delta),\ w=\det(\mathbf P,\mathbf m)/\Delta\)，
在 \(D=0\) 上只剩
\[
 F_d=\Delta R-\frac{s j}{2h}-d\det(\mathbf P,\mathbf m)=0 .          \tag{5}
\]

按 BC §5，\(D=0\) 一般光滑，h 号在 \(h=p=0\) 处由
\(h=-3p^2/(4n)\) 延拓。每侧恰有两端，在同一条同胚实线的分量上。
两端均 \(A\to+\infty\)，\(B^2/A^3\) 趋向 \(20q^2-440q+143\) 的两根，
\(j/A^{11}\) 趋于异号非零值。这些性质只读 G 或对固定 b 保持相同首项。
此时 \(h\sim10AB,\ s\sim2AB,\ \Lambda\sim22AB\)，
\(\Delta=O(A^{3/2}),\ R=O(A^{17/2})\)。又
\(\mathbf P=-\mathbf a/4+(x/2-2\alpha,y/2-2\beta)\)，
\(\mathbf m\) 两分量分别为 \(O(A^7),O(A^{15/2})\)。所以
\[
       F_\Lambda/j\longrightarrow 7/40,\qquad
       F_0/j\longrightarrow -1/10.                                \tag{6}
\]
亦可直接比较 \(6h^2F_d\) 的最高权项，见脚本。

取 \(hH<0\) 一侧的这条实线，\(H\ne0\)。两端都在
\[
        |h|>8|H|/11,\qquad 1/2<\gamma=8/5+4H/(5h)<8/5 .             \tag{7}
\]
若全线保持 (7)，两函数各自在两端异号，故 B、C 各得一点。
否则从两端分别走到首次 \(\gamma=1/2\)。每段上两函数在远端异号，
在首次到达处因 \(\Lambda=0\) 取相同值，且一般这个值非零。
所以两段**各自**在开段内至少有一个零点，即使两段共用同一终点也不重。
这样选出的根不会触及 h 极点或 C 的实平方障碍。

## 3. 同一铅笔上的一般性

先只删 G 的坏集。要求 \(c_1 c_2\ne0\)，
\(\mathbf c=(c_1,c_2)=(x/2-2\alpha,y/2-2\beta)\)。
在 (7) 的闭边内（包括 \(\gamma=1/2\)）有 \(huv\ne0\)。
若 \(\Delta=0\)，则 \(\mathbf a=\xi\mathbf c\)，
\(\mathbf P=\kappa\mathbf a,\ \kappa=1/\xi-1/4,\ \xi\ne0\)。
此时
\[
 F_d=-(s+\kappa d)\det(\mathbf a,\mathbf m).
\]
沿这条直线，\(s\) 关于 \(\xi\) 的二次首项为 \(c_1c_2/8\)；
\(\xi(s+\kappa\Lambda)\) 的三次首项为 \(-7c_1c_2/32\)。
故两种 \(s+\kappa d\) 的零点都只给有限个旗，且只读 \(x,y,z\) 和斜率。
再用 \(D_{S_3}=-2h\) 排掉这些旗。因此在 \(D=0,\Delta=0\)
的所用区域，两种 \(s+\kappa d\) 都非零；这些旗本身也只有有限个，
因为 D 在直线上一般不恒零。按 (4)，再删 b 的真坏集，
它们处处满足 \(\det(\mathbf a,\mathbf m)\ne0\)。这就排除了 (5) 的假根。

现在把 \(Y_{16}\) 也作为自由坐标。固定 d 的带旗关联 (3) 在
\(huv\ne0\) 上为不可约的十五维开片。确实以旗、目标和 w 为变量，
先解 \(S_3\)，再用 (4) 解 \(S_2,S_1,\tau\)。它支配
\(\mathcal H=Y_{16..30}\)，因为 BC §5、BG §5 已证一般
\(\mathcal H\) 的 60 枚复旗全都简单且满足
\(huv\Lambda w(u^2+v^2)\ne0\)，两组共 120 个 \(Y_{15}\) 高度两两互异，
BG 的剩余导数也通过。故在每张带旗关联上，失去这些条件的部分维数至多 14。
投影到十五维 \((G,b,Y_{16})\) 时仍可全部删去，包括 \(\Lambda=0\) 的公共终点。
另外，该投影若不支配，则删去整张像；若支配，由特征零一般光滑性可要求
所有纤维点简单。于是铅笔和相应高度面横截，且同一 t 不会在两枚不同选点上重复。

综上，对于一般 \(G,b\)，可先选一个一般 \(Y_{16}\) 作上述论证。
两枚 t 及其旗不随 \(Y_{16}\) 改变，故它们对一般 \(Y_{16}\) 同时通过守卫。
应用 §1 的真门结论，再只对 \(Y_{16}\) 取极限，得到每枚 t 的整条闭包结论。

## 4. 任意截距时保持有限穿越值

固定一般 G，记 \(M=1+\|b\|\)。在 (7) 闭边的有界旗集上，h 离零。
对 (3) 中的 t、w，系数两列为 \((\mathbf P,-s),(\mathbf a,d)\)，
由 §3 排除 \(\Delta=0=s+\kappa d\) 后处处独立。
故在任一这样的紧集上 \(|t|=O(M)\)。

两端由 (4) 得 b 对 \(F_d\) 的贡献至多 \(O(M A^4)\)。
在零截距下，(6) 给 \(|F_d|\gg A^{11}\)，故远端的根须满足
\(A^7=O(M)\)。又 \(|\Delta|\asymp A^{3/2}\) 因 \(c_1\ne0\)，
于是 \(|t|=|j/(2h\Delta)|=O(A^7+M)=O(M)\)。
这里用的是同一条固定 D 曲线，常数可依赖 G 和预取的斜率。
取一般 b 趋向指定截距，选一枚 t，按界取收敛子列并固定 B 或 C 的类别。
对子列中的每个 t，任意指定的 \(Y_{16}\) 和十一低槽已同时获保护，
所以同一极限 t 仍保护全部这些槽。

[bc_four.py](bc_four.py) 从形式除法核验 (4)、两种 (5) 的首项、
截距权界及 \(\Delta=0\) 的首项。运行 `python -B bc_four.py`，仅需 python-flint。
端的穷尽和两图的真门穿越直接用上述 BC、BF、BG 的证明。
