# Chow 变换 V　光滑完全交平均的连续线性右逆

手证。\(X\subset\mathbf P^N\) 光滑射影连通，\(n=\dim X\)，
\(1\le q\le n\)，\(\omega\) 为限制的 Fubini–Study 形式，积分归一。
给定正整数 \(d_1,\ldots,d_q\)，取独立的环境次数 \(d_i\) 超面，
参数为相应射影空间的乘积 \(P_{\mathbf d}\)。
各空间按酉对称幂内积取不变概率，积测度为 \(\nu_{\mathbf d}\)，写 \(D=\prod_i d_i\)。
对光滑实函数 \(b\) 令
\[
 A_{\mathbf d} b=\frac1D\int_{P_{\mathbf d}}
 b(t)[X\cap H_{t_1}\cap\cdots\cap H_{t_q}]\,d\nu_{\mathbf d}(t).
 \tag{1}
\]
删去非横截的零测参数。像为光滑形式，因完全关联空间在 \(X\) 上是射影丛的纤维积，
(1) 等于从这张光滑真下沉映射沿纤维积分，故 \(A_{\mathbf d}\) 在光滑拓扑连续。
独立高斯超面的 Poincaré–Lelong 平均给 \(A_{\mathbf d}1=\omega^q\)。
同调类是 \((\int b)\{\omega^q\}\)，因每份横截的类已确定。

**结论**　从积分零的光滑函数到实光滑 \(d\)-恰当 \((q,q)\) 形式，
\(A_{\mathbf d}\) 满且有连续线性右逆。

## 一　单个射影空间的对数势

在 \(\mathbf P^b\) 与其对偶用标准 Hermitian 内积反线性识别，
令 \(x=|v^*w|^2\)，代表 \(v,w\) 为单位向量。考虑积分核 \(\log x\)，
相对于不变概率定义算子 \(L\)。在均值零的光滑实函数上它为拓扑同构。

以 Hopf 映射拉到单位球，分解为相位不变的球谐函数。
第 \(2j\) 阶恰为双齐次 \((j,j)\) 的调和多项式的限制，奇阶为零。
固定 \(v\)，对其射影稳定群平均后，
任一该阶项 \(Y(w)\) 化为 \(x\) 的次数至多 \(j\) 多项式。
这可先对其余坐标酉平均，再用 \(\|w\|^2=1\) 看出。
且与所有低次多项式正交，在 \(x=1\) 取值 \(Y(v)\)。
球上 \(x\) 的分布为 \(b(1-x)^{b-1}dx\)，
由独立标准复高斯的平方模服从指数分布得到。
故平均正是 \(Y(v)P_j(x)/P_j(1)\)，其中
\[
 P_j(x)=\frac{(-1)^j}{j!(1-x)^{b-1}}
 \frac{d^j}{dx^j}\{x^j(1-x)^{b+j-1}\},\qquad
 P_j(1)=\binom{b+j-1}{j}.
\]
该式的低阶正交性直接用分部积分。

于是 \(j\ge1\) 时本征值为
\[
 \lambda_j=\int_0^1 b(1-x)^{b-1}\log x
       \frac{P_j(x)}{P_j(1)}\,dx
 =\frac{(-1)^{j-1}b}{j(j+b)\binom{b+j-1}{j}} .
 \tag{2}
\]
在零端分部积分的边界项至多为 \(O(x(1+|\log x|))\)，
在一端至少余一因子 \(1-x\)。倒数为 \(O_b((1+j)^{b+1})\)。
球面光滑函数的谐展开在每阶 Sobolev 范数收敛，
由 Laplace 本征值 \(2j(2j+2b)\) 和椭圆估计知乘此倒数仍连续保持光滑性。
原积分核绝对可积且逐点 \(L^1\) 范数一致有界，故逐阶算式确给原积分算子。

用次数 \(d_1\) 的等距归一 Veronese 齐次坐标把 \(X\) 嵌入上述
\(\mathbf P^b\)。给光滑实函数 \(f\) 于 \(X\)，连续线性延拓到
\(\mathbf P^b\) 再减均值，例如固定管状邻域和截断。
取 \(h_f=d_1 L^{-1}\tilde f\)。由 Poincaré–Lelong，
\[
 d_1^{-1}\int h_f(t)[X\cap H_t]\,d\nu_{d_1}(t)=dd^c f .
 \tag{3}
\]
在 \(dd^c\) 下单个对数的极化项被均值零消去。

## 二　任意余维

给定实光滑恰当 \(\Theta\) 为 \((q,q)\) 型，线性连续取
\(U\in C^\infty_{\mathbf R}(\Lambda^{q-1,q-1}X)\) 满足 \(dd^cU=\Theta\)。
例如用 Kähler 度量和 \(\bar\partial\)-Green 算子 \(G\)，
\(\partial\partial^*G\Theta=\bar\partial\bar\partial^*G\Theta=\Theta\)，
则 \(-\partial^*\bar\partial^*G^2\Theta\) 施 \(\partial\bar\partial\) 即为
\(\Theta\)。按 \(dd^c\) 归一调整常数再取实部。

对 \(i=2,\ldots,q\)，各自在第 \(d_i\) 个 Veronese 上取任意正定 Hermitian 矩阵，
得归一形式 \(\omega_{i,A_i}\)，为带光滑严格正概率密度的超面平均除以 \(d_i\)。
在每一点这些形式遍历所有正定型，如 III 中所述。
以独立矩阵组成的乘积 \(E_\mu=\prod_{i=2}^q\omega_{i,A_{\mu i}}\)
逐点张满实 \((q-1,q-1)\) 型，因复化后任意指标单项均可分解成 \((1,1)\) 的外积。
由紧性取有限张表在每点仍满。取光滑右逆得 \(U=\sum_\mu f_\mu E_\mu\)，
系数光滑且连续线性依赖 \(U\)。

将 (3) 的 \(h_{f_\mu}\) 各乘后续槽的独立概率密度，求和成
\(B_{\mathbf d}\Theta\)。独立的超面平均在完全关联空间按因子纤维积分恰给各形式之积，
故
\[
 \int B_{\mathbf d}\Theta\,d\nu_{\mathbf d}=0,\qquad
 A_{\mathbf d} B_{\mathbf d}\Theta
 =\sum_\mu dd^c f_\mu\, E_\mu=\Theta .
\]
\(q=1\) 按空积为一。以上不要求 \(B_{\mathbf d}\) 对所有次数有一致范数。
