# 大半差、物理 K 趋零的无界四次因子恰有一支

采用 [CONSTANT-ESCAPE](CONSTANT-ESCAPE.md) 的 26 个一般固定量、
七行和物理缩放。\(K_{\rm raw}>0\) 为未缩放半差首项平方，取正首项。
写 \(y_0=\bar S_{13}\)，\(A_9=\bar{\mathcal A}\)，
\(e=\operatorname{sgn} A_9\)，s 为平方根常数。仍要求
\(y_0,\bar j,A_9,\bar R_{15}\) 非零。

**定理。** 当 \(K_{\rm raw}\to+\infty\)，四次因子无界且
\(K=\rho^8 K_{\rm raw}\to0\) 的实解只有一条分支。
它是正则真门，二次项严格主导，\(a=\rho^2a_{\rm raw}=1\)。
令 \(t=\rho^2\)，则
\[
 t\sim\frac{A_9}{4y_0 K_{\rm raw}},\qquad
 b_{\rm raw}\longrightarrow y_0/4,\qquad L\longrightarrow5/4,\qquad
 s\sim -40(y_0/A_9)^4 K_{\rm raw}^5.
\]
用 [CONSTANT-ORIENTATION (1)](CONSTANT-ORIENTATION.md) 取向，任意有界
待测常数 \(s_*\) 下该支的贡献为
\[
 (\nu,\nu\operatorname{sgn}(s-s_*),\nu\operatorname{sgn}(k(s-s_*)))
                         =(e,-e,1).
\]
其中 k 取未缩放除法坐标。另有一个更宽的排除。
**二次项严格主导、\(|L|\to\infty\)** 时，若 \(K_{\rm raw}\ge c>0\)
且 \(K/L^2\to0\)，则无解。这里允许物理 K 趋于正数或趋于无穷。
本文不计算其它尺度的总度，不判定 \(d(6)\)。

## 1. 二次主导且 L 无界

仍记 \(x=S_{14},y=S_{13},p=x-4,\beta=y-4b,\ j=S_{11}-3xy/4\)。
取上游 [synthesis](https://github.com/nuodeng33/open-math-lean-studies/tree/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis)
的 a-quadratic-quartic.md 的变量。即取振幅 \(KL\)，
\[
 \epsilon=1/L,\quad \delta=K/L^2,\quad
 U=-u/L,\quad W=-w/L,\quad \gamma=g_4/L^2,\quad
 r=\epsilon\rho^{17}\bar R_{15}/K=O(\epsilon\rho^9).
\]
这里 \(u,w\) 为除法变量，\(g_4\) 如 CONSTANT-ESCAPE §1；
旧文的 \(q,G,S,J\) 分别为 \(\beta,\gamma,y,j\)。
只用 \(E_0,E_1,E_2,E_3,E_5,E_6\) 为零，\(F_5\) 是旧文 §1
由 \(E_5,E_1,E_2\) 的精确消项除以 \(\epsilon\) 所得。

**去掉 K 有界条件。** CONSTANT-ESCAPE §2 的 w 上界仍成立，
因为 \(K=o(L^2)\) 时旧 \(B_*/K=|L|\)。
假设 \(|u|\gg|L|\)。若 \(|u|^2=O(|L|^3)\)，该节第一张
\(A_3\) 图仍有 \(\delta_{\rm chart}/D_{\rm chart}^2\to0\)，直接矛盾。
若 \(|L|^3=o(|u|^2)\)，在该节的权表给 K 权 \(2t_{\rm wt}\)，
并用 \(g+K/4\) 作 g 坐标。五行所有权上界不变。
此时从 E 和 \(D_2\) 先得
\(w=O(\max(|b|,|y|)L^2/|u|),\ (g+K/4)/u\to-1/2\)。
含 K 的同权项均因 \(K=o(L^2)\) 严格较小，故仍得最后的
\(-29/4\) 矛盾。因此 U、W 有界。

置 \(M=\max(|\beta|,|j|,|\epsilon y|)\)。
若 \(|\gamma|\to\infty\)，由 \(E_1,E_2\) 得 \(U\to0,\ W=o(M)\)，
再由 \(E_0\) 得 \(\beta=O(|j|+|\epsilon y|)=o(|y|)\)。
上游 §1 的 \(F_5\) 对 \(\gamma\) 至多二次，首表给
\(F_5/(\gamma^2 y)\to12\)，矛盾。
若 \(\gamma\) 有界，取极限值为 c。由 \(E_1\) 得
\(c\ne1,\ U\to2/(c-1)\)。其余行 \(E_0,E_2,E_3,E_5,E_6\)
的单项都含 \(W,r,\beta,j\) 之一，或同时含 \(\epsilon\)
和奇数下标的 S。\(E_2\) 对 W 的主元趋于 \(2(c-1)\)，故 \(W=O(M)\)。
除 M 后 \(r/M\to0\)。由 \(E_2\) 解 W 的首式，将
\(E_0,E_3,E_5,E_6\) 各乘 \((c-1)^4\) 后取
\(\beta,j,\epsilon y\) 三列，三阶子式的 gcd 为 \(c^3(c-1)^6\)
乘非零常数。因此 \(c=0\)。

**先取粗界。** 此处 \(E_0,E_2\) 关于 \(W,\beta\) 的首层矩阵可逆，
所以 \(\beta=O(|j|+|\epsilon y|)=o(|y|)\)。设
\[
 \mathcal T=\gamma+\epsilon(1-\epsilon)(4S_{12}-x^2)/8,\qquad
 N=\max(|\epsilon|\,|\rho|^9,|\mathcal T|M,|\delta|M).
\]
和 CONSTANT-ESCAPE §3 一样，应用上游 §§2、3 对
\(r,F_5,E_3,E_6\) 的展开。这里的估计只用 \(\epsilon,\delta\to0\)
及 \(r=O(\epsilon\rho^9)\)，不对物理 K 本身估计。得
\[
 j-\beta=o(M),\quad (\mathcal T+\delta)M=o(N),\quad
 \epsilon\mathcal A+\delta(-2\beta-\epsilon y/4)=o(N),\quad
 \mathcal T\epsilon y=o(N).
\]
故 \(|\epsilon y|\ll|j|,\ \beta\sim j,\ \mathcal T\sim-\delta,\
\delta\sim\epsilon\mathcal A/(2j)\)。特别
\(\mathcal T=\epsilon\theta,\ \delta=\epsilon\Delta\)，
\(|\theta|\asymp|\Delta|\asymp|\rho|^4\)。这一推导没有使用
\(E_4=0\)。

**第二次比较，不需要给 \(|\epsilon|\) 下界。**
解 \(E_0,E_1,E_2\) 得 \(U,W,r\)，其余标签保持不动。
在 \(\epsilon=\gamma=\delta=0\) 有精确解
\[
             U=p/2,\qquad W=\beta/2,\qquad r=r_0=j+p\beta/4.
\]
导数矩阵三行是 \((\beta,p,1),(-2,0,0),(0,-2,0)\)。
以帽号记代入后的函数。此处逐项微分给出
\[
 \widehat E_6=0,\qquad
 (\partial_\epsilon,\partial_\gamma,\partial_\delta)\widehat E_6
                     =(0,0,p r_0).                                \tag{1}
\]
这些等式保留全部标签，因此在代入 \(\mathcal T=\epsilon\theta,\
\delta=\epsilon\Delta\) 后，减去 \(\epsilon p r_0\Delta\)
的余项在解析函数环中恰可提出 \(\epsilon^2\)。

具体的权界如下。赋物理标签各自的权，
\(\bar R_i/\bar R_{15}\) 随缩放带 \(15-i\) 权，另赋
\(\beta,\mathcal T,\delta\) 权 \(5,4,4\)，把 \(\epsilon\) 作参数。
三主元递推至八权，\(\hat r\) 在五权前为零，
\(\widehat E_6\) 在七权前及八权为零。
七权项对 \(\mathcal T,\delta\) 线性，关于 \(\epsilon\) 的常数项
为零，一次项为 \(-2\mathcal T y\)。由 (1) 在所有权上的整除性，
实际分支上有
\[
 \begin{aligned}
 r-r_0&=O(\epsilon\rho^5),\\
 0=\widehat E_6&=\epsilon p r_0\Delta+
    \epsilon^2\{-2\theta y+O(|\rho|^9+|\epsilon|\,|\rho|^7)\}.
 \end{aligned}
\]
由 r 的定义，\(r_0=O(\epsilon\rho^5)\)。
首项因而是 \(O(\epsilon^2\rho^9)\)，而
\(|\theta y|\asymp|\rho|^7\)，矛盾。

## 2. 有限 L 的互补行

现在 \(K\to0\)，按 CONSTANT-ESCAPE §§4–6 只余二次主导，
\(\xi=L-1\to1/4\) 或 \(-1/2\)，且 \(K\sim4\xi^2\mathcal A/y\)。
按上游 a-quadratic-regular.md §1 改回振幅 K，
\[
 U=-u,\quad W=-w,\quad \gamma=g_4,\quad
 r=\rho^{17}\bar R_{15}/K,\qquad t=\rho^2.
\]
用修正坐标
\[
 Z=(1+2\xi)(U+1+2\xi)+4\gamma
   -\xi(2\xi+1)x/2+(\xi-1/2)(S_{12}-x^2/4)
                      +(\xi+1/2)(B_{14}/B_{15})\beta.
\]
先把 r 视作变量，\(B_i=r\rho^{15-i}\bar R_i/\bar R_{15}\)。
用 \(E_0,E_1,E_2\) 及 Z 定义解 \(U,W,r,\gamma\)。
中心为 \((-1-2\xi,0,0,0)\)，主元行列式为 \(-4\xi^3\)。
已知 \(\beta=o(\rho^3),\ Z=O(\rho^6)\)，后者由
CONSTANT-ESCAPE §5 的 \(N_*\) 估计。给 \(\beta,Z,K\) 权 \(3,6,6\)，
取 \(E_3,E_4,E_5,E_6\) 的权九部分，再令其中 \(\beta=0\)，
记为 \(a_*,b_*,c_*,d_*\)。令 \(P=c_*+2d_*\)。精确地
\[
 \begin{aligned}
 \partial_Z P&=2\xi^4 y,\\
 a_*&=\xi^2\mathcal A-yK/4,\\
 c_*&=-P+(8\xi^2+2\xi-1)yK/2,\\
 b_*&=P/2+(2\xi^2-2\xi+1)yK/8 .
 \end{aligned}                                                     \tag{2}
\]
**不能只看前三个零条件。** 直接取互补 \(E_7\)，十二权前为零，
十二权部分令 \(\beta=0\) 得
\[
             yP/4-(3+4\xi)(4\xi-1)y^2 K/16 .                       \tag{3}
\]
这是直接代入七行模型的计算，不除以 u。
实际解有 \(P=o(\rho^9)\)，而 \(|y^2K|\asymp|\rho|^{12}\)。
所以 \(\xi=-1/2\) 的极限不可能。此处若先用 u 消互补行，
正好在 \(u\to0\) 的地方漏掉 (3)。

## 3. 提升唯一的真实支

令 \(\lambda=1/K_{\rm raw}\)，使用实坐标
\[
 d=K/t^3=K_{\rm raw}t,\quad t=\lambda d,\qquad
 Q=\beta/\rho^3,\quad \zeta=Z/t^3 .
\]
有 \(d\to A_9/(4y_0)\ne0\)，\(Q\to0\)。将实际
\(r=\rho^{11}\bar R_{15}/d\) 代入，上一节解得的 r 除以
\(\rho^3\) 首式为 \(-\xi Q\)。因此可先确定 Q，亦可直接对
\((U,W/\rho^3,Q,\gamma)\) 使用四主元。因旧主元列 r 换成
\(\beta\) 的行列式乘 \(\xi\)，新行列式为 \(-4\xi^4\)。
三行依次除以 \(\rho^3,1,\rho^3\)，Z 定义不除。
这些等式在 \(t=0\) 附近均实解析。确实负 t 时可暂取纯虚
\(\rho\)，各行除过所列幂后只出现 \(\rho^2=t\) 的整数非负幂，
因为物理次数给每行固定的奇偶性，且每个奇标签至少三权。

余三行 \(E_3,E_5,E_6\) 取 \(E_5+2E_6,E_3,E_5\)，
除以 \(\rho^9\)。由 (2) 和权界延拓到 \(\lambda=0\)，
同样只含 t 的非负整次。以 \(\zeta,d,\xi\) 作列，第三行先加第一行，
首式逐次解出
\[
 P/\rho^9=0,\qquad \xi^2 A_9-y_0 d/4=0,\qquad
                   (8\xi^2+2\xi-1)y_0 d/2=0.
\]
主元依次为 \(2\xi^4 y_0,\ -y_0/4,\ (8\xi+1)y_0d\)，均非零。
首式也唯一确定有界 \(\zeta\) 的极限。
故在 \(\xi=1/4\) 以实解析隐函数定理得到唯一支，且对
26 项一起有局部解析提升。

在此 \(u\to3/2,\ w\sim-y/4,\ \Lambda\sim y/2,\ k\sim-y/2,\ T=o(y)\)。
所以 \(uwk\ne0\)，互补行随之成立。两道门守卫乘 \(4uw\)
后分别为 \(4Tuw+2\Lambda k,\ 4Tuw+2k(k+2\Lambda)\)，
都等价于 \(-y^2/2\)。因此确有实际六门。
由 (2) 的第四式读出未缩放行
\[
 k_{\rm raw}(s-s_*)\sim (5/256)t^{-8}A_9,\qquad
 k_{\rm raw}\sim -t^{-3}y_0/2 .
\]
代入 \(t\sim A_9/(4y_0 K_{\rm raw})\) 得首页的 s。
因 Laurent 首项非零，沿支 \(ds/dK_{\rm raw}\ne0\)，
连同 26 项的局部解析解给完整原图正则性。

## 4. 取向

以 CONSTANT-ORIENTATION (1) 的原始列为准，固定 \(K_{\rm raw}\)。
列换到 \((d,Q,\xi,U,W/\rho^3,\gamma)\)，符号为
\(-\operatorname{sgn}t\)。六个对角导数分别为
\(-K_{\rm raw}t^2,-4,t^2,-t^3,-t^2,-t^4\)。
行换到旧六行 \(E_0,E_1,E_2,E_3,E_5,E_6\) 的符号在缩放前为负，
因为末两行是 \(2G,-2J\) 模前四行。再作物理缩放并按 §3 约去幂次，
总幂为 \(13+14+15+17+25+27-6-27=78\)。
行变换符号亦为 \(-\operatorname{sgn}t\)，故此时的六阶行列式
与原六阶行列式同号。

添末列 \(\zeta\) 和末行 \(Z-t^3\zeta\)，行列式乘 \(-t^3\)。
将该行移至第四行，列换为
\(U,W/\rho^3,Q,\gamma,\zeta,d,\xi\)，两次排列都为奇。
最后三行改成 §3 次序的行列式为 2。
故扩展行列式符号为四阶主元和末三个主元的乘积符号，
即 \(\operatorname{sgn}(y_0 d)\)。
原六阶行列式的符号便为 \(-\operatorname{sgn} y_0\)。
因 \(u_{\rm raw}=u/t^3\)，得到 \(\nu=\operatorname{sgn}(t y_0)=e\)。
再用 §3 的两项渐近式得到所列贡献。

用 Python 3.12、SymPy 1.14、python-flint 0.9，沿用
CONSTANT-ESCAPE 的上游目录 D，保留断言运行
`python -B large_thin.py "$D/synthesis"`。
[脚本](large_thin.py) 从旧式重算 (1)–(3)、首层秩、端点主元和
主要取向因子。先前的粗界与七行换元分别引用上游和
CONSTANT-ESCAPE。经典证明及符号计算，未作 Lean 形式化。
