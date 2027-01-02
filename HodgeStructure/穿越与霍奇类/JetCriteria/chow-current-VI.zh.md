# Chow 变换 VI　所有多次数共用的正平均邻域

手证，记号同 V。在实光滑恰当 \((q,q)\) 形式的 Fréchet 空间中，
存在与 \(\mathbf d\) 无关的零邻域 \(\mathcal U\) 使
\[
 \forall\,\Theta\in\mathcal U,\quad
 \forall\,d_1,\ldots,d_q\ge1,\quad
 \omega^q+\Theta=A_{\mathbf d} b,\qquad b\in C^\infty(P_{\mathbf d}),\
 \int b=1,\quad b\ge\tfrac14 .
 \tag{1}
\]
零邻域可用固定有限阶 \(C^s\) 范数的一枚开球。
均值和不等式都在 V 的参数空间上，未声称密度上界一致。

## 一　退到重超面的平均

记 \(\mathbf1=(1,\ldots,1)\)，\(h\) 为 \(P_{\mathbf1}\) 上任意光滑正概率密度。
按此选 \(q\) 个超平面，单位系数代表为 \(\ell_i\)。另取独立的
标准复高斯齐次多项式 \(G_i\)（标准酉对称幂内积），使用
\[
 F_{i,\epsilon}=\ell_i^{d_i}+\epsilon G_i,\qquad \epsilon>0 .
\]
射影化后的概率律与单位代表的相位无关。
相对于 \(\nu_{\mathbf d}\) 有严格正的光滑概率密度 \(h_\epsilon\)。
这是平移高斯在射影径向、相位和紧超平面参数上积分所得；
对固定 \(\epsilon>0,\mathbf d\)，各阶微分有可积高斯主控。

断言对每份固定的 \(\mathbf d\)，
\[
 A_{\mathbf d}h_\epsilon\longrightarrow A_{\mathbf1}h
 \quad\text{在 }C^\infty(X)\text{ 中}.
 \tag{2}
\]
先在 \(\mathbf P^N\) 证明。几乎处处 \(\ell_i\) 独立，
\(\ell_1^{d_1},\ldots,\ell_q^{d_q}\) 为正规序列，
其基本循环为 \(D[\ell_1=\cdots=\ell_q=0]\)。
在此完全交附近族平坦，循环连续。任意固定光滑测试形式的配对
被其极化余质量上界乘归一化质量所控，质量恒定。
故支配收敛给弱收敛。这里亦可对每组系数固定后沿 \(\epsilon\) 所在代数直线特化。
需证序列收敛时，在每个序列上先去掉可数个坏参数零集。

令 \(T_\epsilon h\) 为上述归一化环境平均，\(\epsilon=0\) 取线性截面平均。
从单位超平面选择到扰动测度的操作及平均均 \(U(N+1)\) 等变。
故复射影空间上任意若干基本向量场的 Lie 导数作用在 \(T_\epsilon h\)
上，等于 \(T_\epsilon\) 作用在 \(h\) 的相应 Lie 导数上，取两侧一致的群作用约定。
这些光滑形式作为测度的范数由相应导数的上确界乘固定常数所控，
同样适用于变号的导数，且不依赖 \(\epsilon\)。

基本向量场逐点张满，故有限坐标片上每一阶坐标导数在 \(L^1\) 一致有界。
取更高阶 Sobolev 嵌入，所得表在每个有限 \(C^s\) 范数下相对紧。
结合弱极限得环境上光滑收敛。
最后把平均限制到 \(X\)。
环境完全关联空间在射影空间上为光滑真下沉映射，
沿纤维积分与限制到 \(X\) 交换，故得 (2)，无须对任一奇异极限流强行求拉回。

## 二　先留余量，再消去误差

按 V 只在次数 \(\mathbf1\) 上取固定小邻域使
\(h=1+2B_{\mathbf1}\Theta\ge1/2\)。
给定任一 \(\mathbf d\)，由 (2) 得
\[
 R_\epsilon=\omega^q+2\Theta-A_{\mathbf d}h_\epsilon
 \longrightarrow0
\]
光滑成立，且每项恰当。此时才用 \(B_{\mathbf d}\)，
取 \(\epsilon\) 足够小使 \(\|B_{\mathbf d}R_\epsilon\|_\infty\le1/2\)。
则
\[
 b=\tfrac12(1+h_\epsilon+B_{\mathbf d}R_\epsilon)
\]
满足全部要求。零邻域的大小只由 \(B_{\mathbf1}\) 决定。
