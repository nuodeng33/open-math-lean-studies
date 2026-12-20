# 在同一取向下结算平方根常数投影的各端

沿 [CONSTANT-POLES](CONSTANT-POLES.md) 的曲线取向，在一般 26 项的实纤维上
固定正则截值 K。令 \(q=\sqrt K>0,\ s=S_0\)，待测目标的常数为 \(s_*\)。
每一支写
\[
 \nu=\operatorname{sgn}dK,\qquad
   (N,H,Z)=\sum\big(\nu,\ \nu\operatorname{sgn}(s-s_*),\
                             \nu\operatorname{sgn}(k(s-s_*))\big).
\]
下表的 N、H、Z 只标各组的贡献。令
\(e=\operatorname{sgn}A_9,\ \epsilon=\operatorname{sgn}\tau\)，
\(n\) 是 [第一六次式](CONSTANT-FIBRE.md) 页的 \(B_0\) 的非零实零点数
（不数其导数）。令 \(\mu_\pm\) 为 [两轴页](CONSTANT-AXIS.md)
分别取正负 U 的极限，若没有这两支，则下表相应整行读零。

| 端 | N | H | Z |
|---|---:|---:|---:|
| 大 K，\(T\to0\) | 0 | 0 | \(n-2\) |
| 大 K，平衡的第二六次式 | 0 | 0 | 0 |
| 大 K，u 轴 | 0 | \(-\operatorname{sgn}(y)(\operatorname{sgn}\mu_+-\operatorname{sgn}\mu_-)\) | \(-\operatorname{sgn}\mu_+-\operatorname{sgn}\mu_-\) |
| 大 K，十二次共振 | \(-2e\) | \(2e\) | \(-2\) |
| 小 K，[十三次族](SMALL-CONSTANT.md) | \(-\epsilon\) | 式 (5) | \(e\epsilon\) |

因此大 K、四次因子参数 a、b 有界的**全部**实解有
\[
              N=-2e,\qquad Z=n-4-\sum_{\pm}\operatorname{sgn}\mu_\pm .
\]
两值直接由高部读出。特别是两种 p 符号的共振根给相同的净贡献。
小 K 的表项目前只计十三次族。上表外的无界旗或其它小 K 分支
不能按零处理。完整常数命中数还需计入[有限极点的穿越](CONSTANT-POLES.md)。

## 1. 曲线符号确实给原 A 定向

按 CONSTANT-POLES §1 的行列，在 \(u\ne0\) 上消比例变量 r，
得到
\[
 \nu=-\operatorname{sgn}\left(u
       \det\frac{\partial(E,D_2,D_1,P_7,G,J)}{\partial(a,b,L,u,w,g)}\right),
 \qquad E=S^\circ_3-S_3 .                                        \tag{1}
\]
具体地，后三行中，保留第一行，后两行换成 G、J，因子 \(-u^2\)，
再以 \(-u\) 解 r，两个余子式给 (1)。把最后一行 dK 替换为
\(d\mathcal E\)，\(\mathcal E=k(s-s_*)\)，同样有
\[
 \operatorname{sgn}d\mathcal E
 =\operatorname{sgn}\left(u
       \det\frac{\partial(E,D_2,D_1,P_7,G,J,\mathcal E)}
                       {\partial(a,b,L,K,u,w,g)}\right).
\]
这次直接消 r 用第五行第七列，与先用最后一行消 K 后的第五行第六列相差一个负号。
所得符号等于[原定向](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-orientation.md)
的 \(-\operatorname{sgn}\mathcal J\)。
为核对，令 \(U_{\rm old}=-u,\ W_{\rm old}=-w,\ L_{\rm old}=L\)，
\(G_{\rm old}=[X^4](e_{\rm div}W+V)\) 取自 [DIVISION (1)](DIVISION.md)。
对 g 的斜率为 \(-1\)。则 [FOURTEEN §2](FOURTEEN.md) 的 k 等于本页的 \(-k\)，
该页八行在逐次减去前四行的倍数后恰为
\[
              E,D_2,D_1,P_7,\mathcal E,2G,-2J,-2J' .
\]
[脚本](constant_orientation.py) 在有理多项式环中检验全部八行。
旧的源列 \((K,U_{\rm old},W_{\rm old},L,G_{\rm old},b,a)\) 换过来符号为负，
七行变换的符号也为负。固定 K 正时，再恢复旧文中各行及各变量的 K 幂
均保向。最后旧分母的符号为 \(-\operatorname{sgn}u\)，恰与上式相反。
因而使用 \(\mathcal E\) 的全曲线有向和就是已有 \(I_A\) 的相反数，
不能把它作为另一个独立的非零判据。使用 s 的交数则多乘
\(\operatorname{sgn} k\)。

## 2. 大 K 的四组贡献

**第一组。** 改用 J、\(J'\)，行变换符号为
\(-\operatorname{sgn}((h+B_{15})/u)\)，故 (1) 的前因子改为
\(\operatorname{sgn}B_0\)。按 \(\beta,L,p,U,V,g\) 的次序，
前三主元为 \(-3p/16,3p/4,M'(p)/p\)，末三行行列式为
\(6B_0(p\beta/32)^2\)。列变换保向。于是
\(\nu=-\operatorname{sgn}(p M'(p))\)。
\(p^3M(p)\) 六次、根简单，两端同号，导数的符号和为零。
因 s 在负端，H 也为零。
\(Z=\sum_{M=0}\operatorname{sgn}(p M' B_0)\)。
由 \(M=-p B_0'\)，这是 \(B_0^2\) 在这些临界点的二阶导数符号和取负。
两条半轴上 \(B_0^2\) 都在两端发散到正无穷，临界点简单，
二阶导数符号和各为 1。另有 n 个 \(B_0\) 零点给正贡献，故 \(Z=n-2\)。

**第二组。** 取 \(U,V,\gamma,l,c,p\) 为列，变换符号为 p 的符号，
因为 \(\partial_c\beta\) 与 \(\beta\) 同号。前四行先各除去
\(p\beta,p,\beta,p\beta\)，乘积符号为 \(p\beta\) 的符号。
归一后的四阶主元与 p 无关，且 \(\sigma\) 翻转时
同时翻 \(U,V,l\) 三列坐标与后三行的函数号，行列式不变。
把 G 换成消差行只乘正主元。记该组六次式为 \(B_6(p)\)。
末两行依次对 p、c 的主元符号为 \(B_6'(p)/p^3\) 与
\(\sigma p^2\beta J_c'\) 的符号，列次序是 c、p。
连同 \(-\operatorname{sgn}u\)，每根 \(\nu\) 只差统一符号等于
\(\operatorname{sgn} B_6'\)。故 N、H 均为零。
同一 p 的两支 k 符号相反，s 都在负端，故 Z 也为零。

**第三组。** 对 [两轴 §4](CONSTANT-AXIS.md) 的 K 归一式，
行换到 \(D_2,P_7,E,G,D_1,J\)，列换到
\(g/K,a,w,u/K,K(3b-y),L\)，两个排列都为偶。主元依次为
\(2U,-yU^2,2U,-37y/96,U^2,5U^2 y/4\)，故
\(\nu=-\operatorname{sgn}(yU)\)。用 \(k/K\to yU/3\) 即得表中值。

**第四组。** 用 [共振页](RESONANT-FIBRE.md) 的
\(V,\gamma,r,\lambda,X,p\) 为列。因
\(\partial_r\beta\to4\beta,\ L=K/\lambda,\ u_X=p\)，
变换符号为 \(pL\) 的符号。各行乘 t 的幂之和 23，
在消差中以 \(2(g+K/4)>0\) 乘 G。前三行主元积为 \(-2m^2\)，
第四行 F 对 \(\lambda\) 的主元等价于 \(tm/2\)。
末两行除以 \(t^2\) 并各乘 m，再按共振页 (7) 消 X。
第二行主元为 \(-4pmA_9\)，解出后第一行对 p 的导数为
\(N_{12}'(p)/(4p^6 A_9)\)，\(N_{12}\) 即该页 (8)。
因列序是 X、p，末两行行列式的符号为 \(mpN_{12}'\) 的符号。
代入 (1) 并用 \(u\sim-pL/2\) 得
\[
                    \nu=-\operatorname{sgn}(pN_{12}'(p)).
\]
正负半轴各贡献 \(-e\)。结合 s 在负端且 \(\mathcal E\) 符号为 e 即得表中值。


## 3. 十三次中心上的单位度

只在这一节用 [小 K](SMALL-CONSTANT.md) 的 \(d=p\beta\) 和
\(h=(d-m)/(4d)\)。在该页 (5) 的曲线 \(F=0\) 上定义
\[
 \mathscr D=p^2/2+2\beta^2/p-P_0p+2Q_0\beta+(n_0-mQ_0)/p
                                +a_* /(p\beta-m),                    \tag{2}
\]
\(n_0\) 为该页小写 n，故 \(J_0=p(d-m)(D_0-\mathscr D)\)。
将曲线按 \((-F_\beta,F_p)\) 定向，以 \(\partial_{\parallel}\)
记沿这一向量的导数。对一般系数 F 的实曲线光滑，原点处可看线性项，
其它地方由独立的一次系数及一般光滑性得到。

取 \(U,V,\gamma,h,p,\beta\) 作列。因 \(L=\tau/(Kp\beta h)\)，
列变换符号为 \(\epsilon\)。各行乘 t 幂的符号仍为
\(\operatorname{sgn}t\)。高四行在 r 由 \(p,\beta\) 固定时，
最后一列用 h，行列式为 \(4h d^3\)。
末两行对 \((F,J_0)\) 的正负因子为
\(\operatorname{sgn}((d-m)/(hd)^3)=1\)。代入 (1)，因 \(u\sim-pL/2\)，得
\[
 \nu=\epsilon\operatorname{sgn}\big(p(d-m)
                 \det\partial_{p,\beta}(F,J_0)\big)
      =-\epsilon\operatorname{sgn}\partial_\parallel\mathscr D .       \tag{3}
\]
因此只需计算 (2) 在 \(D_0\) 的度。

沿实曲线，\(|p|\to\infty\) 时 \(\mathscr D\to+\infty\)，由小 K 页
的三种 \(\beta\) 根首项即知。有限 p 时 \(\beta\) 不会发散。
\(p=0,\beta\ne0\) 处有 \(2\beta^2+n_0-mQ_0=O(p)\)，
是可去点，先解析补上。余下的极点为原点与 \(d=m\)，都简单。
因而可以在充分负的高度计算同一个度。
原点附近 \(\mathscr D\sim(n_0-mQ_0)/p\)，
\(\partial_\parallel p\to-(n_0-mQ_0)\)，给 \(+1\)。
在 \(d=m\) 处，极点的方向由
\(-a_*\partial_\parallel d\) 给出。对
\[
              f_c(p)=p^3 F(p,c/p)
\]
有 \(\partial_\parallel d=f_c'(p)/p^2\)。
\(f_m\) 是偶六次式，其实根成正负对，导数号相消。故得单位度。
结合 (3)、小 K 页的 (2)，即得这组的 N、Z。

## 4. 同组的实际高度符号

由小 K 页 (1) 和 (3)，H 等于
\[
 e \sum_{\mathscr D=D_0}
             \operatorname{sgn}\big((d-m)(3d+m)\partial_\parallel\mathscr D\big).
                                                                        \tag{4}
\]
按上节的端点计算，在充分负的 \(D_0\) 处原点权为 \(-1\)，
\(d=m\) 的所有负端权相同，贡献仍相消。
将 \(D_0\) 增加到要求值。\(d=m\) 是极点，有限高度处唯一可能的权变化
来自 \(c=-m/3\)。每个横截点令 (4) 跳
\(-2e\operatorname{sgn}(m f_c')\)。所以
\[
 \boxed{ H=e\left(-1-2\operatorname{sgn}m
          \sum_{\substack{f_{-m/3}(p)=0\\\mathscr D(p,-m/(3p))<D_0}}
                     \operatorname{sgn} f_{-m/3}'(p)\right). }         \tag{5}
\]
此处只用非零实根。横截性可由 \(\ell,n_0\) 的独立性及
\(f_c\) 的非零首尾取得。即使 \(\mathscr D\) 在切口上临界，
沿定向小弧比较两个端点与权的跳变也得同一公式。

[核验器](constant_orientation.py) 运行
`python -B constant_orientation.py`，依赖 python-flint、SymPy、同目录
[两次除法](division.py)、[常数行](constant_fibre.py) 和 [旧行](fourteen.py)。
脚本检查行等价和线性主元，并在小 K 页的样本、\(\tau=1\) 下用线性子结式
回代和有理根隔离独立取得依 p 排序的五个实方向
\((-1,-1,1,-1,1)\)，以及 \(H=-1\)。样本不参与一般度数的证明。
以上是经典证明与精确核验，不包括 Lean。
