# 固定全部余式时的两条退化轴及一对平方根常数极限

沿用 [CONSTANT-FIBRE](CONSTANT-FIBRE.md) 的 A 图。
固定 \(S_{14},\ldots,S_1\) 和全部十二项 R，取一般实标签，
只放开 \(s=S_0\)。记 \(q>0,\ K=q^2,\ N=\max(q,|L|)\)，
\(p=x-4a,\ \beta=y-4b,\ j=z-3xy/4,\ T=j+3p\beta/4\)，
其中 \(x=S_{14}, y=S_{13}, z=S_{11}\)，取 \(yj\ne0\)。
定义
\[
 v=z/y,\qquad
 \Delta=16x^2-24xv+6v^2-16S_{12}+24S_9/y .
\]
这里 v 只在已完成 [DIVISION](DIVISION.md) 的六、五次消元后使用。

**定理。** 在 \(q\to+\infty\) 的实逆列上假定 \(a,b\) 有界。

* \(p\beta\) 离零有正距离。
* 若 \(\max(|u|,|w|)/N\to\infty\)，则只能是 u 主导，且 \(3b\to y\)。
  这样的分支恰在 \(\Delta<0\) 时出现，共两支，按
  \[
                U=\pm\sqrt{-37/(8\Delta)}
  \]
  区分。每支对所有充分大的指定 q 都给一组正则真门。
  每条上述逆列最终落在这两支的并中。

具体地，在相应分支上
\[
 \frac uK\to U,\qquad a\to x-v-\frac1{4U},\qquad
 w\to-\frac{y}{32U^2},\qquad
 \frac{s}{K^2}\to\mu(U)=\frac{19}{20}
                   +\frac{37U}{80}(7v-5x)+U^3 C ,
\]
\[
 C=\frac{-8S_{10}+16S_{12}(x-v)+12S_7/y-12S_9(x-v)/y
          -8x^3+16x^2v-9xv^2+v^3}{5}+\frac{4y^2}{9}.
\]
因此
\[
               \boxed{\mu(U)+\mu(-U)=19/10}.
\]
至少一支在正端给出任意充分大的 s，交换末门再给一个有序真逆。
这不涉及中间的 s 是否全部可达。

[固定上游的极点计算 §3](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-polar-axis.md)
有同一个判别量，其二次方程除以 \(-y^2\) 后是
\(8\Delta+37c^2=0\)，与此处 \(c=-1/U\) 对应。
那一页固定 \(S_0\) 而放开 \(R_3\)，这里一直精确匹配 \(R_3\)，
重新解出 \(S_0\) 和它的首项。

## 1. 大小估计

记 [CONSTANT-FIBRE (3)](CONSTANT-FIBRE.md) 的两个斜差为 \(D_2,D_1\)，
对应核验器的 A、D。其余沿用该页 \(P_7,G,J,J',k,\Lambda\)。
可在一般的 26 项上只讨论所有主元非零的逆，见该页 §1 的投影论证。
有 \(|uw|=O(N^2)\)。若某个大项 m 满足 \(|m|/N\to\infty\)，
则另一项为 \(O(N^2/|m|)\)。
由大项对应的 D 行，有 \(g=O(N^2+|m|)\)。
若 \(m=w\)，或 \(m=u\) 且 \(3b-y\) 离开零，
小项对应的 D 行对大项平方的系数分别为 1 或 \(3b-y\)，于是
\[
 |m|^2=O\big(N^3+N|m|+(N^2+|m|)N^2/|m|\big).
\]
故 \(|m|=O(N^{3/2})\)，再回大项行即得
\(g=-K/4+o(N^2)\)。
以下均可抽子列使有界量收敛。

## 2. 排除 \(p\beta\to0\)

反设有此子列，则 \(T\to j\ne0\)，
\(2uw\sim j(L^2+K/4)\)。
先设 \(u,w=O(N)\)，故二者都与 N 同阶，\(g=O(N^2)\)。
写 \(l=\lim L/N,\ \kappa=\lim K/N^2,\ F=l^2+\kappa/4>0\)，
\(U_0=\lim u/N,\ W_0=\lim w/N\)。
两 D 行除以 \(N^3\)，由 p 或 \(\beta\) 的极限为零，
先得 \(g/N^2\to-\kappa/4\)，再得 \(pl,\beta l\to0\)。
\(P_7\) 的首式为
\[
          3F\lim(\beta u+pw)/N+8l U_0W_0+\kappa j l/2=0 .
\]
若 \(l\ne0\)，首项为零，余项之和是 \(j l(4F+\kappa/2)\ne0\)。
故 \(l=0,\ \kappa=1\)，而首式迫 p 和 \(\beta\) 都趋零。
此时 \(J/N^5\to-U_0(7U_0W_0/2+j/16)=-jU_0/2\ne0\)，矛盾。

若 \(|m|/N\to\infty\)，先按大项取
\[
 (\eta,\alpha,\varepsilon)=
 \begin{cases}
  (\beta,-y/4,1)&m=u,\\
  (p,1,-1)&m=w .
 \end{cases}
\]
此段先讨论 \(m=w\) 或 \(m=u,\ 3b-y\) 离开零。余下 \(m=u,\ 3b-y\to0\)
将由 §3 一并处理。由 §1，\(P_7\) 中乘 \(\beta u+pw\) 的系数
\(3L^2+K/4-2g\sim3(L^2+K/4)\)，其余项为 \(O(N^3)\)。
所以 \(\eta m=O(N),\ \eta\to0\)。
小项 D 行中，大项平方系数趋于 \(\alpha\ne0\)。
高次项中有 \(\eta L(L^2+3K/4)=O(N^4/|m|)\)，
乘小项的部分也为 \(O(N^4/|m|)\)。其余误差为
\(O(N^2+N|m|)=o(m^2)\)。因此 \(|m|^3=O(N^4)\)。

置 \(C_0=\lim\eta m/N,\ D_0=\lim m^3/N^4\)。
小项 D 行乘 \(m/N^4\)，再将 \(\varepsilon G\) 除以 \(N^5\)，得到
\[
 \alpha D_0+C_0 l(l^2+3\kappa/4)=0,\qquad
 \kappa(3l^2/4+\kappa/8) C_0-4\alpha l D_0=0 .
\]
消元后 \(C_0\) 的系数为
\(4l^4+15\kappa l^2/4+\kappa^2/8>0\)，故 \(C_0=D_0=0\)。
再由 \(P_7/N^3\) 得 \(jl(4F+\kappa/2)=0\)，即 \(l=0,\ \kappa=1\)。
分别取 J 或 \(J'\) 除以 \(mN^4\)，极限均为 \(-j/2\)，矛盾。

这些首式只需两个指数。写 \(\xi=m/N\)，则
\(1\ll|\xi|=O(N^{1/3})\)，大项为 \(N\xi\)，小项为 \(O(N/\xi)\)，
\(\eta=O(1/\xi)\)。将各行按上文除过后，
[核验器](constant_axis.py) 检查每个单项 \(N^i\xi^h\)
满足 \(i\le0,3i+h\le0\)，且等号 \(3i+h=0\) 只出现
\((0,0),(-1,3)\)。后者给 \(D_0\)，包括最后一行也如此。

## 3. \(3b-y\to0\) 时的唯一可能尺度

现在 \(m=u,\ |u|/N\to\infty,\ 3b-y\to0\)。
置 \(T_*=z+(a-x)y\)，于是 \(\beta\to-y/3\ne0,\ T-T_*\to0\)。
由 \(D_2\) 的 \(u^2\) 系数 \(a-x\)，有
\[
  2g=(x-a)u-K/2+o(N^2).
\]
\(P_7\) 中 \(u^2\) 系数为 \(4ab-2ay-4bx-z+2xy\)。
除以 u 再代上式，得到
\[
 T_*u=3\beta(L^2+K/4)+o(N^2).
\]
确实，两个平方系数合并后恰给 \(-T_*\)；
\(\Lambda=O(N)\) 使 \(g\Lambda/u=O(N^3/|u|+N)=o(N^2)\)。
故 \(|u|\gtrsim N^2,\ w=O(1),\ g=O(|u|)\)。
从 \(D_1\) 又得 \(3b-y=O(N/|u|)\)。

取 \(n=\sqrt{|u|}\)，赋 \(L,u,w,g,K,3b-y\) 权 \(1,2,0,2,2,-1\)。
除以相应的 n 幂后用原符号写极限，尤其 \(u=\pm1\)，K 此时允许等于零。
\(D_2,P_7,D_1,S^\circ_3-S_3\) 的权为 \(4,4,3,2\)，
依次以 \(2u,-yu^2,u^2,2u\) 为主元解得
\[
 \begin{gathered}
 g=(x-a)u/2-K/4,\qquad a=x-v-(L^2+K/4)/u,\\
 (3b-y)_{\rm scaled}=-Ly(3K+20L^2)/(12u^2),\qquad
 w=-y(L^2+K/4)^2/(2u^2).
 \end{gathered}
\]
这里第三项指 \(n(3b-y)\) 的极限。代入 J 的七次权项，恰为
\(5Lu^2 y(3K+4L^2)/12\)，故 \(L=0\)。
随后 G 的六次权项为
\[
                     u y(8\Delta u^2+37K^2)/192 .
\]
删去 \(\Delta=0\) 即得 \(K>0,\ \Delta<0\)。所以原来 \(|u|\asymp K\)，
且 \(L/q\to0\)，可直接将上面的 n 换成 q，把首式的 K 取成 1。
现在 \(u=U\)，其余极限如定理。
这也排除了 §2 余下的 \(p\beta\to0\) 情形，因为该极限中
\(p=4v-3x+1/U\)，固定 \(x,y,z,S_{12}\) 后，仅一个 \(S_9\)
可能使它为零。

## 4. 下一阶、守卫和实际常数

前一个系统以 q 归一后的六行在 \(1/q=0\) 处解析。
首四个主元如 §3，J 消元后对 \(L/q\) 的主元为 \(5U^2 y/4\)，
G 在 \(L/q=0\) 上对 \(u/K\) 的主元为 \(-37y/96\)。
故每个首式点有唯一实解析近支。这尤其给
\(L=O(1),\ 3b-y=O(1/K)\)。

改取 \(L,u,w,g,K,3b-y\) 的权 \(0,1,0,1,1,-1\)，以 K 归一。
这时 \(D_2,P_7,S^\circ_3-S_3,G\) 仍是上一系统在 \(L/q=0\)
时的四个首式，依次锁定 \(g/K,a,w,u/K\)。
接着用 \(D_1/K,J/K^3\) 的首式解 \(K(3b-y),L\)，
顺序主元为 \(U^2,5U^2y/4\)。因此近支还对 \(1/K\) 解析。

具体的末项计算可直接用 [CONSTANT-FIBRE (2)](CONSTANT-FIBRE.md)。
取 \(S_0=0\) 建立
\[
                       Z=k S^\circ_0-2wF_6 .
\]
由上述六个方程的主项代入，有
\[
 \lim k/K=Uy/3,\qquad
 \frac{\lim Z/K^3}{Uy/3}
       =\mu(U)-\frac{3}{320}(8\Delta U^2+37)=\mu(U).
\]
[脚本](constant_axis.py) 从两次除法提取首式，先不施加
\(8\Delta U^2+37=0\) 而核对这个恒等式。
守卫满足
\[
 H_L=T+\Lambda k/(2uw),\qquad H_p=T+k(k+2\Lambda)/(2uw).
\]
\(\Lambda=O(1)\)，故 \(H_p/K\) 有非零极限。因为 U 与 \(S_7\) 无关，另有
\[
 \partial_{S_7}\lim H_L=-56U^2/15,\qquad
 \partial_{S_7}\mu=12U^3/(5y).
\]
两者均非零，故一般情形可同时取 \(H_L\) 极限与 \(\mu\) 非零。
连同 \(uwk\ne0\)，这给实际回读的真门。
\(s=\mu K^2+O(K)\) 且 \(s/K^2\) 对 \(1/K\) 解析，
所以 \(\partial_q s=4\mu q^3+O(q)\)。
各支对其余 26 项也光滑，因而每个充分大 q 上的逆对原目标是正则的。

在本目录运行 `python -B constant_axis.py`，
依赖 [constant_fibre.py](constant_fibre.py)、python-flint 与 SymPy。
程序核验上述主项、主元及导数的精确代数部分。
本文只增补这两类有限旗极限，未主张所有有界或无界旗均有同一符号，
也未判定 \(d(6)\)。
