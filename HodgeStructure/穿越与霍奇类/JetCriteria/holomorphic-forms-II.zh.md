# 全纯陈形式 II　全档满射及无需射影投影的内在模型

## 一　外乘与收缩

\(U\) 为 Hermitian \(n\) 维空间，\(\epsilon_i\) 表示正交单位基的外乘，
\(\iota_j\) 为相应收缩。对余切正交基 \(dz_i\) 置
\[
 P=\sum_{i,j}\epsilon_i\iota_j\, dz_i\wedge d\bar z_j
 \quad\text{作用于}\quad B=\bigoplus_{l=0}^{n-1}\Lambda^lU .
\]
则 \(P^m,\ 0\le m\le n-1\) 的全部 \((m,m)\) 坐标系数
合在一起是 \(\bigoplus_l\operatorname{End}\Lambda^l U\) 的复基。

确实将字正规排序时用
\(\iota_j\epsilon_i=-\epsilon_i\iota_j+\delta_{ij}\)。
\(P^m\) 中的 \(dz^I\wedge d\bar z^J\) 系数最高项为
\((m!)^2\epsilon_I\iota_J\)，指标均按升序。
两次跨过的总负号相消，分别交换 \(I\) 和 \(J\) 的顺序也同时改两号。
其它项的外乘与收缩个数都严格小于 \(m\)。
形如 \(\epsilon_I\iota_J\) 的字本身为基，
因在次数 \(<m\) 上为零，次数 \(m\) 上按固定号给全体矩阵单位。
故结论成立。

因此
\[
 \sigma\longmapsto
   \left(i^m\operatorname{Tr}(\sigma P^m)\right)_{0\le m\le n-1}
 \tag{1}
\]
在各次数保持、自伴随的 \(\sigma\) 上到全部实 \((m,m)\) 型为实同构。
两边的实结构来自 Hermitian 伴随及通常实形式，(1) 保实，
复化后由上段和迹非退化即得。

在 I 的射影空间上，\(\beta\) 在 \(V=L\oplus Q\) 的原始块上
为 \(Q\) 到 \(L\) 的 \((0,1)\) 形式。在仿射原点取标准坐标，
\(L\) 的局部架为 \((1,z_1,\ldots,z_n)\)，故该块为
\(-\sum_j d\bar z_j\,e_j^*\)。于是 \(F_Q=\beta^*\wedge\beta\)
在原点的矩阵为 \((dz_i\wedge d\bar z_j)\)。
移到外幂，并限制在无 \(L\) 的块上，恰得 \(P\)。
故 I (2) 在 \(t=0\) 的全部 \(\mathcal L_a\) 同时满射。

若 \(X\) 是任意光滑 \(n\) 维射影簇，取 \(n+1\) 个一般线性投影
\(X\to\mathbf P^n\)，可要求在每点至少一个投影在此点平展。
事实上固定点处无基点且切向满秩是非空开条件，
\(n+1\) 份同时失败的关联余维在每根参数纤维上至少 \(n+1\)，
再取所有 \(n+1\) 张本身无基点的开部。

将 I 的模型逐份拉回取直和，在每点便有一块足以提供 (1) 的全部型。
所用全纯丛始终平凡，总秩 \((n+1)r_n\)。
伴随伪逆 \(\mathcal L^*(\mathcal L\mathcal L^*)^{-1}\)
为全局实解析右逆。对每一份仍可只动 \(B\) 上保次数的 Hermitian 自伴随场。

## 二　在一般 Kähler 流形上只用一份

若只需一张固定全纯丛而不要求它本身平凡，可进一步取秩 \(r_n\)。
给 \(X\) 一份 Kähler 度量，令
\(V=\mathcal O\oplus T_X\) 为光滑 Hermitian 直和，改其全纯结构为
\[
 \bar\partial_V=
 \begin{pmatrix}
  \bar\partial&\beta\\0&\bar\partial_{T_X}
 \end{pmatrix},\qquad
 \beta(v)(\bar w)=g(v,\bar w).
\]
\(\beta\) 是平行的 \((0,1)\) 形式，因 Kähler 无挠性，
其协变外微分及伴随的协变外微分均为零。
故此三角算子平方零，确给出一张全纯丛。
取其至 \(n-1\) 次的外幂直和，沿 \(\mathcal O\) 的子块
\(A\) 与 \(T_X\) 给出的商块 \(B\) 重作 I 的度量。
同理 \(t=K^{-1}\) 归一后得到至多 \(a-1\) 次多项式。

这里无需初始陈形式全零。以 \(h_0=h(1,0)\) 为固定初始度量，
则对每个 \(K>0\)
\[
 \operatorname{ch}(h(K,0))=\operatorname{ch}(h_0).
\]
事实上 \(\tau=0\) 时曲率因上述平行性为分块对角，
联络关于 \(K\) 的导数为严格分块下三角，取外幂后仍然如此。
各次陈形式的 \(K\) 导数即为零，由普通陈–Weil 变分公式中矩阵乘积的迹为零得出。

把 I (1) 改作
\[
 P_a(t,\tau)=K^{1-a}\bigl(\operatorname{ch}_a(h(K,\tau))
                           -\operatorname{ch}_a(h_0)\bigr).
 \tag{2}
\]
这仍使 \(P_a(t,0)=0\)。
此时 \(V\) 上商块曲率为 \(F_{T_X}-K\beta^*\wedge\beta\)，
在任意一点的酉基上 \(\beta^*\wedge\beta\) 正是上述矩阵
\((dz_i\wedge d\bar z_j)\)。在外幂商块取 \(K^{-1}\) 倍的曲率极限就是 \(-P\)。
故 \(t=0\) 的线性化仍为 \(D\mathcal L\)，
其中每档 \(\mathcal L_{m+1}\) 与 (1) 只差一份固定非零实数。
在 Kähler 度量实解析时所有初始数据及逐点逆亦实解析。
