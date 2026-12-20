# 物理 K 趋于无穷的二十条无界旗分支

沿用 [单项式页](LARGE-CORE.md) 的七行、消差行 \(\mathcal G\) 及矩阵 M。
固定一般 26 项，记未缩放标签为横线，特别要求
\(\bar y\bar j\bar A_9\ne0\)，\(A_9\) 见 [共振页](RESONANT-FIBRE.md)。
取正的 \(q_{\rm raw}=\sqrt{K_{\rm raw}}\to\infty\)，考察范围
\[
 \max(|a_{\rm raw}|,|b_{\rm raw}|)\to\infty,\qquad
 a_{\rm raw}=o(K_{\rm raw}^{1/4}),\qquad b_{\rm raw}=o(K_{\rm raw}^{3/8}).
                                                                    \tag{1}
\]

**定理。** 在 (1) 上恰有二十支，按二次主导及一次主导各十支。
每支对所有充分大的指定 \(q_{\rm raw}\) 给一组正则 A 真逆，
且 \(s/K_{\rm raw}^2\) 收敛到非零实数。每类各有四支趋向正端，六支趋向负端。
按 [CONSTANT-ORIENTATION](CONSTANT-ORIENTATION.md) 的约定，
这二十支在任意固定 \(s_*\) 下合计
\[
                          (N,H,Z)=(0,0,-4).
\]
穷尽指任意满足 (1) 的逆列最终落在这二十支的并上。这里不计算物理 K
趋于正有限值或零的贡献。

## 1. 两个尺度

按 [CONSTANT-ESCAPE §1](CONSTANT-ESCAPE.md) 取 \(\rho\to0\)，令
\[
 (a,b)=(\rho^2a_{\rm raw},\rho^3b_{\rm raw}),\quad
 q=\rho^4 q_{\rm raw},\quad K=q^2,\quad
 S_i=\rho^{16-i}\bar S_i,\quad B_i=\rho^{32-i}\bar R_i/K .
\]
\(L,u,w,g\) 的物理权为 \(4,6,7,8\)。用 \(\rho\) 使 a、b 有界并至少一个极限非零，
则 (1) 等价于此时 \(q\to\infty\)。下文均可抽子列使所需的比值有极限。
记
\[
 x=S_{14},\quad y=S_{13},\quad z=S_{11},\quad j=z-3xy/4,\qquad
 p=x-4a,\quad \beta=y-4b,\quad T=j+3p\beta/4.
\]
当 a、b 的极限都非零，\(T/(p\beta)\to3/4\)，与
[单项式页 §1](LARGE-CORE.md) 首段完全相同。该处只用了有界系数估计和极限首式，
故仍排除。余下二次主导可先取 \(a=1,b\to0\)，允许 \(\rho\) 纯虚，
主位移 u、L、g 仍实。一次主导取 \(b=1,a\to0\)，\(\rho\) 有符号。
实际提升时恢复实坐标。

暂用 \(N=\max(q,|L|), l=L/N,\ \kappa=K/N^2,\ F=l^2+\kappa/4\)。
这里 N 是尺度。将两种情形依次记为
\[
\begin{array}{c|cccccc}
 &m&n&\eta&\Omega&\alpha&J_m\\ \hline
 a=1 &u&w&\beta&y&-1/4&J\\
 b=1 &w&u&p&1&1&J'
\end{array}
\]
\(D_m,D_n\) 相应取 \(D_2,D_1\) 或 \(D_1,D_2\)。

### 过大位移

若某个位移与 N 之比无界，沿子列设其模为 \(M_*\gg N\)，这里 \(\gg\)
表示比值趋于无穷。由 E 另一项为 \(O(N^2/M_*)\)，大项的 D 行给
\(g=O(N^2+M_*)\)。若大项是 n，小项的 D 行对大项的平方系数离开零，
于是由 [两轴页 §1](CONSTANT-AXIS.md) 得 \(M_*=O(N^{3/2})\)，
\(g=-K/4+o(N^2)\)。这时 \(P_7\) 的 \(3N^2 Fpn\) 或 \(3N^2 F\beta n\)
为唯一主项，矛盾。故可设大项是 m。一次主导同样得 \(|m|=O(N^{3/2})\)。

二次主导先排除 \(|u|\gg N^{3/2}\)。令 \(B_*=\max(|b|,|y|)\)，
由 E 有 \(w=O(B_*N^2/|u|)\)。把 \(D_1\) 除以 \(B_* u^2\)，
除平方项外均为 \(o(1)\)。确实各项含奇量，奇标签及 b 均为 \(O(B_*)\)，
带 w 的项按上述界估计。故 \(3b-y=o(B_*)\)，\(\beta\sim-y/3\)。
\(D_2\) 先给 \(2g=(x-1)u-K/2+o(N^2)\)。
将 \(P_7\) 除以 uy 并按 [两轴页 §3](CONSTANT-AXIS.md) 合并平方系数，得
\[
 (1-x+z/y)u=3(\beta/y)N^2 F+o(N^2).
\]
这里 \(z/y=O(|\rho|^2)\)，故 \(u\sim-N^2 F,\ w=O(|y|)\)，
\(D_1\) 再给 \(3b-y=O(|y|/N)\)。用该页的中间权
\((L,u,w,g,K,3b-y)\mapsto(1,2,0,2,2,-1)\)，以 N 归一，
再把奇行除以 y。由于 \(b,w,N(3b-y)\) 除以 y 后有界，其余奇标签除以 y
均有界，低权项仍趋零。写 \(U=u/N^2\)，则 J 的首式为
\(5lU^2(3\kappa+4l^2)/12=o(1)\)，迫 \(l\to0,\kappa\to1\)。
该页的 \(\Delta\to0\)，故 G 的首式为 \(37U/192=o(1)\)，矛盾。

以下两种主导均有 \(\chi=m/N,\ 1\ll|\chi|=O(N^{1/2})\)，
\(g=-K/4+o(N^2)\)。写
\[
 C=\eta\chi,\quad D_0=\Omega\chi^3/N,\quad
 V=uw/N^2,\qquad M_*'=\max(|C|,|j|,|D_0|).
\]
E 给 \(V=O(|\eta|+|j|+|\Omega|/N)=O(M_*')\)。
按 [两轴页 §2](CONSTANT-AXIS.md) 取首式，有
\[
 V=jF/2+o(M_*'),\qquad 3FC+(4F+\kappa/2)jl=o(M_*').                \tag{2}
\]
为说明在标签也趋零时的误差，将 \(E,D_n,P_7,\pm G,J_m\)
分别除以 \(N^2,N^3/\chi,N^3,N^5,N^5\chi\)，二次用正 G，一次用负 G。
代 \(m=N\chi,\ n=NV/\chi,\ \eta=C/\chi\)，每项写作
\(N^{-i}\chi^h\) 乘有界系数。含 \(C,j,V\) 之一的项称第一类，
其余系数为 \(O(|\Omega|)\)。[脚本](core_branches.py) 逐项核对以下界。

* \(i\ge0,\ h\le3\)。在 \(i=0\) 时只有第一类，且 \(h\le0\)。
* \(i=1\) 的第一类有 \(h\le2\)。E 的两类均有 \(h\le0\)，
  \(P_7\) 的两类均有 \(h\le2\)，且 \(P_7\) 在 \(h=2\) 时系数为 \(O(|\Omega|)\)。

这已给出 (2)。若 \(|\chi|^2/N\) 离开零，则 \(|D_0|\gtrsim|\Omega\chi|\)，
故 \(j=o(M_*')\)，(2) 迫 \(C,V=o(M_*')\)。
于是总有 \((|C|+|j|+|V|)|\chi|^2/N=o(M_*')\)，
其余三行只需保留 \((i,h)=(0,0),(1,3)\)。
由 \(D_n,\pm G\) 得
\[
 \alpha D_0+Cl(l^2+3\kappa/4)=o(M_*'),\qquad
 \kappa(3l^2/4+\kappa/8) C-4\alpha lD_0=o(M_*').
\]
消元系数 \(4l^4+15\kappa l^2/4+\kappa^2/8\) 离开零，故
\(C,D_0=o(M_*')\)，由 (2) 有 \(l\to0,\kappa\to1\)，
此时 \(J_m/(N^5\chi)=-j/2+o(M_*')\)，矛盾。

### 过大的 g

现有 \(u,w=O(N)\)。如 \(|g|\gg N^2\)，两 D 行给 \(u,w=o(N)\)。
一次主导时 \(\mathcal G/(N^2g^2)\to-24\lim F\)，矛盾。
二次主导写 \(M_1=\max(|\beta|,|j|,|y|/N)\)。
\(D_1-2gw=O(N^3 M_1+N^2|w|)\)，故 \(w=o(N M_1)\)。
再由 E 得 \(\beta=O(|j|+|y|/N)=o(|y|)\)，于是
\(\mathcal G/(yN^2g^2)=-6F+o(1)\)，仍矛盾。
最后两常数即 \(\mathcal G\) 六权部的二次 g 系数给出，
二次主导时先取 y 的一次项。

## 2. 首式矩阵与两个退化点

取 \(Q=q\) 当 \(L=O(q)\)，取 \(Q=L\) 当 \(|L|\gg q\)。
更新 \(l=L/Q,\ \kappa=K/Q^2,\ \gamma=g/Q^2\)，
\(X=m/Q,\ W_0=n/Q\)。[单项式页 §2](LARGE-CORE.md) 的论证给
\(W_0\to0\)，并在极限有
\[
 2(\gamma+\kappa/4)X=4l(l^2+3\kappa/4).
\]
取该页五行及其矩阵 M，令 \(\delta=y/Q\) 或 \(-4/Q\)，则
\[
 M(X,l,\gamma,\kappa)(W_0,\eta,j,\delta)^t=o(M_0),\qquad
 M_0=\max(|W_0|,|\eta|,|j|,|\delta|).                              \tag{3}
\]
确实最高权部在 \(W_0=\eta=j=0\) 时恒为零，
次高权部的常数项在二次主导时为 y 的倍数加 \(o(|y|)\)，
各更低权的常数项也为 \(O(|\Omega|)\)。
第一、二、四列在 \(\kappa=1\) 时总独立，所以 \(M_0=O(|j|)\)。

### \(L=O(q),\ X\to0\)

此时 \(l\to0\)，在 \(X=l=0\) 时第二、三列仅 E 行非零，
故 \(W_0,\delta=o(M_0),\ 3\eta\sim j\)。
此时 \(\mathcal G/(q^6\Omega)\) 的极限由该行六权部给出。
二次主导取 y 导数，一次主导直接取值，依次为
\(-3\gamma(\gamma-1/4)/2\) 及其四倍，故 \(\gamma\to\gamma_0=0\) 或 \(1/4\)。

由 \(D_m\) 得
\(l=cX+o(|X|)+O(1/q)\)，\(c=(2\gamma_0+1/2)/3\)。
再用 \(D_n,P_7,\pm G,J_m\)，其最高权部在 \(X=l=W_0=0\) 时恒零，
故除以 \(\max(|W_0|,|\eta X|,|\delta|)\) 后，
\((W_0,\eta X,\delta)\) 归一向量给出下列三列的非平凡关系，
这里 M 仅取后四行，
\[
 \left(M_1,\quad \frac{d}{dX}(M_2+3M_3),\quad M_4\right)
       \Big|_{l=cX,\ X=0,\ \gamma=\gamma_0,\ \kappa=1} .
\]
下标为列号，先沿 \(l=cX\) 求导。代入 l 所引起的
\(O(|\eta|/q)=o(|\delta|)\)，因为 \(\eta=o(|\Omega|)\)。
但 \(D_n,P_7,J_m\) 的三阶子式对两个 \(\gamma_0\) 都非零，矛盾。

### \(|L|\gg q\)

这里 \(l=1,\kappa\to0,\gamma\to2/\lim X\)。
[单项式页 §2](LARGE-CORE.md) 的四阶子式只允许 \(X\to2\)，
此点第一、二列独立，故
\(|W_0|+|\eta|=O(|j|+|\delta|)\)。令 \(t=1/L\)，
\(\kappa=Kt^2\)，将
\[
                 D_2,\ D_1,\ E,\ \mathcal G,\ P_7,\ J_m
\]
依次乘 \(t^3,t^3,t^2,t^6,t^3,t^5\)。二次主导再将除首行之外的各行除 y。
分别使用下述四列，列出 \(\rho=\kappa=0\) 时对所有小 t 的精确解及前四行主元
\[
\begin{array}{c|c|c|c}
 &\text{列}&\text{解}&\det\\ \hline
 a=1&(u/L,w/(yL),b/y,\gamma)&(2-t,-t/4,1/4,1-3t+t^2)&32(t-1)^8(t^2-3t+1)\\
 b=1&(u/L,w/L,a,\gamma)&(t,2,0,1)&128
\end{array}
\]
上述界保证所考察点在 \(t=0\) 落在表中。
视 \(1/K\) 为独立有界小参数，只用于 \(B_i\)。方程对
\((t,\rho,\kappa,1/K)\) 解析，二次主导中各奇量都可提出 y。
消去前四行，余两行记为 \(P_*,J_*\)。

以下列出需要的消项及其验证方法。

1. 在 \(\kappa=0\) 时，\(P_*,J_*\) 的 \(\rho^0,\ldots,\rho^4\)
   各系数对全部小 t 恒零。在 \(\rho=\kappa=0\) 时，
   \(\partial_\kappa(P_*,J_*)\) 依次为
   \((-t/4,-t(t-2)(5t-4)/8)\) 及 \((t,4t)\)。
   [脚本](core_branches.py) 用上表主元逐阶作克拉默消元，
   四阶项中包含二阶修正的二次项。最低的余式标签物理权为 17，
   故不进入这些检验。
2. 在 \(t=0\) 时两行均可提出 \(j/\Omega\)，阶为
   \(d=2\) 或 5。确实最高权部令 \(j=0,\eta=W_0=0\) 时，
   \(E,D_n,P_7,J_m\) 恒零，剩下两行能解主位移和 \(\gamma\)，
   由上表主元及分块即知。这里可将 \(j/\Omega\) 视为独立参数。
3. 在 \(t=\kappa=0\) 时任取小的 \(\rho\ne0\)，有精确中心
   \(p\beta=m_0=-4j,\ u/L=-p/2,\ w/L=-\beta/2,\ \gamma=1\)。
   由 [共振页 (3)–(5)](RESONANT-FIBRE.md) （包括 \([(G_*)_1]=0\)）
   得
   \[
   P_*=J_*=0,\qquad \partial_t P_*=A_9/\Omega,\quad
   \partial_\kappa P_*=m_0/(2\Omega),\qquad
   \partial_t J_*=\partial_\kappa J_*=0.
   \]
   具体地，在解好的四行上该页 F、\(H_*\) 分别等于归一的
   \(P_7,J\)（未除 y）。对固定的 \(\rho\ne0\)，
   其 \(\xi\) 为 \(O(|t|+|\kappa|)\)，故 (5) 可直接读出一阶导数。
   一次主导时 \(G=0\) 给 \(J'=(w/u)J\)，中心 \(u/L\ne0\)，
   仍得零导数。这里仅逐个固定 \(\rho\) 求导，随后用上表解析性，
   无需以 \(p\beta\) 作一致主元。

因此以 \(r=|\rho|\) 记，
\[
\begin{aligned}
 P_*&=t A_9/\Omega+\kappa m_0/(2\Omega)
                +O(\kappa^2r^d+|t|\kappa+t^2 r^5),\\
 J_*&=c t\kappa(1+o(1))+O(\kappa^2 r^d+t^2 r^5),\qquad c=-1\text{ 或 }4 .
\end{aligned}                                                       \tag{4}
\]
因 \(t^2=o(\kappa)\)，第二式先给 \(|t|\kappa=o(\kappa r^d)\)。
第一式两主项遂必同阶，\(\kappa\asymp |t| r^4\)。
但于是 \(\kappa^2 r^d+t^2 r^5=o(|t|\kappa)\)，与第二式矛盾。

## 3. 十个实中心

只剩 \(\kappa=1,\ \lim X\ne0\)。在极限代入
\(\gamma=2l(l^2+3/4)/X-1/4\)。
由 (3) 有 \(\operatorname{rank} M\le3\)。以下给出可复算的消元细节，
所有秩检验均在有理数上作。

* 在 \(X^2M\) 中按行指标字典序取五枚四阶子式，
  分别除去 \(X^{6,5,6,4,4}\)。第二枚与其余四枚对 X 的结式的 gcd 为
  \[
    l^{14}(4l^2+3)^{14}(4l^2+1)F_{12}(l)F_{54}(l)
  \]
  至多差非零常数。下标给出两个有理不可约因子的次数，这也定义了两个因子。
  \(l=0\) 时五枚的 gcd 仅有 X 因子。
* 前两枚关于 X 的一次子结式给 \(X=n(l)/d(l)\)，分子分母均与两个因子互素。
  模每个因子代回，五枚全零。\(F_{12}\) 有两个实根，
  前三列的三阶子式全零，而第一、二、四列独立。因此 \(\delta=o(M_0)\)。
  此时 \(M_0=O(|j|)=o(|\Omega|)\)，故可取
  \(\mathcal G/(q^6\Omega)\) 的极限，与 §2 的零位移情形一样取六权部。
  代回 X 后分子与 \(F_{12}\) 互素，故排除。
* \(F_{54}\) 有十个简单实根。前三行的第一、二、三列及第一、二、四列
  分别给出与 \(F_{54}\) 互素的子式。所以 \(|\delta|\asymp M_0\)，并有唯一解
  \[
              f=M(X,l,\gamma,1)(W,C,h,1)^t=0,\qquad h\ne0 .
  \]
  这里 \(W,C,h\) 对应 \(W_0/\delta,\eta/\delta,j/\delta\)。
  二次主导暂取 \(a=1\) 得到的列若含纯虚因子，这些比值仍实。

记 \(D\) 为以下六行对 \((h,C,l,X,W,\gamma)\) 的雅可比行列式
\[
 f_1,\quad -4l(l^2+3/4)+2(\gamma+1/4)X,\quad f_2,\ f_3,\ f_4,\ f_5 .
                                                                    \tag{5}
\]
令 \(\Lambda_0=1/2-l(h-3C),\ k_0=\Lambda_0-CX+4W\)，此处下标表示归一首项。
令 \(Z_0\) 为 \(k(S^\circ_0-s_*)-2wF_6\) 按 M 同一规则取权五得到的行
与 \((W,C,h,1)^t\) 的乘积，取二次主导。一次主导的相应行与此相差
\(2f_4\)，故取值相同。此处 \(s_*\) 在物理缩放后为 \(\rho^{16}s_*\)，
对首项无影响。

按正 l 从小到大，符号为

| X | h | D | \(k_0\) | \(Z_0\) | \(-XhD Z_0\) |
|---|---|---|---|---|---|
| + | − | − | − | − | + |
| + | − | − | − | + | − |
| + | − | − | − | + | − |
| + | + | + | − | + | − |
| − | − | + | − | − | + |

负 l 由 \((l,X,h,C)\) 同时反号得到，\(W,\gamma,k_0,Z_0\) 不变。
(5) 的首两行反号，四列变量反号，故 D 也不变。
表中符号用有理隔离区间（宽至多 \(10^{-100}\)）及 420 位 Arb 球计算；
另逐根核对了 \(W\ne0\) 和
\[
 4(h-3C)XW+2\Lambda_0 k_0\ne0,\qquad
 4(h-3C)XW+2k_0(k_0+2\Lambda_0)\ne0 .                              \tag{6}
\]

## 4. 实提升与方向

现在 Q 取 q，\(L=ql,\ g=q^2\gamma\)。二次主导改用 \(\rho>0,\ a=e=\pm1\)。
取
\[
 \delta=y/q,\quad (u,w)=q(eX,\delta W),\quad
 \beta=\delta C,\qquad h=j/(e\delta)=\rho^6 q_{\rm raw}\bar j/(e\bar y).
\]
每个 h 的符号唯一确定 e，\(\rho\asymp q_{\rm raw}^{-1/6}\)。
把 \(E,D_2,D_1,P_7,G,J\) 除去相应 q 权幂后再分别除以
\((e\delta,e,\delta,e\delta,e\delta,\delta)\)，
即得 (5) 的极限。一次主导用 \(b=1\) 及有符号的 \(\rho\)，取
\[
 \delta=-4/q,\quad (w,u)=q(X,\delta W),\quad
 p=\delta C,\qquad h=j/\delta=-\rho^9 q_{\rm raw}\bar j/4 .
\]
故 \(|\rho|\asymp q_{\rm raw}^{-1/9}\)，
将 \(E,D_1,D_2,P_7,-G,J'\) 除去 q 权幂后再除以
\((\delta,1,\delta,\delta,\delta,\delta)\)，仍得 (5)。

在每个中心附近 h 离开零，按以上关系解 \(\rho\)。
归一方程对 \(q_{\rm raw}^{-1/6}\) 或 \(q_{\rm raw}^{-1/9}\) 解析，
因为最高权部已含 \(W_0,\eta,j\) 之一，二次主导的其余项另可用奇量提出 y。
由 \(D\ne0\) 每个中心在两种主导下各唯一提升一支。
前面逐次抽子列的限制表明，无穷多次落在这些近支以外的逆列不可能存在。

令 \(d_*=e\delta\) 或 \(\delta\)，则实际的
\[
 k_{\rm raw}\sim \rho^{-9}q d_* k_0,\qquad
 k_{\rm raw}(s-s_*)\sim \rho^{-25} q^5 d_* Z_0,\qquad
 \frac{s}{K_{\rm raw}^2}\longrightarrow \frac{Z_0}{k_0}.
\]
\(uwk\ne0\)，且 (6) 即两门守卫
\(T+\Lambda k/(2uw),\ T+k(k+2\Lambda)/(2uw)\) 的非零首项检验。
因此是原门真逆。最后一个极限是非零的解析首项，故
\(\partial_{q_{\rm raw}}s\sim4q_{\rm raw}^3 Z_0/k_0\)，连同 D 得正则性。

在固定 \(q_{\rm raw}\) 时，列
\((h,C,l,X,W,\gamma)\) 到 \((a_{\rm raw},b_{\rm raw},L_{\rm raw},u_{\rm raw},w_{\rm raw},g_{\rm raw})\)
的雅可比符号均为 h 的符号。确实二次主导前两主元为
\(-a_{\rm raw}/(3h),-\delta/(4\rho^3)\)，位移两主元符号积为 \(e\delta\) 的符号。
一次主导交换旗及位移各一次，前两主元为
\(-b_{\rm raw}/(3h),-\delta/(4\rho^2)\)，位移两主元符号积为 \(\rho\delta\) 的符号。
两组行变换符号均为 \(\delta\) 的符号。一次主导交换 D 行与 G 反号相抵，
物理行权和为 112，故有符号的 \(\rho\) 不再改变行符号；
用 \(J'\) 替 J 时 [定向页 (1)](CONSTANT-ORIENTATION.md)
的前因子相应改为 \(-\operatorname{sgn}w_{\rm raw}\)。
所以分别有
\[
 \nu_{\rm 二}=-\operatorname{sgn}(eX\delta hD),\qquad
 \nu_{\rm 一}= \operatorname{sgn}(\rho XhD).
\]
每对相反 l 的 e 或 \(\rho\) 符号相反，故 N、H 各自抵消。
两类的 \(\nu\operatorname{sgn}(k_{\rm raw}(s-s_*))\) 均为
\(-\operatorname{sgn}(XhD Z_0)\)，表的末列和为 \(-1\)，乘四即 \(-4\)。

本目录运行 `python -B large_core.py`、`python -B core_branches.py`，
依赖 python-flint 和 SymPy。前者检验共用矩阵及秩，
后者从原多项式核对补充的尺度、消元、主元、实根与符号。
本页为经典证明与精确计算，未作 Lean 形式化。
