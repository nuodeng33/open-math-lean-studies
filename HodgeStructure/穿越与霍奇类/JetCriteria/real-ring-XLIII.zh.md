# 一条实圈（四十三）两份读数可以远在顶部以下

本页换到任意复维 $d$ 的光滑连通单连通复射影簇 $X$。令 $M=X(\mathbf C)$，$Z=X\times\bar X$，实对角仍记 $\Delta_{\mathbf R}$。记 $E=E_4$，$B=E^2$，$\eta=[C_4]^\vee$ 如[第三十六份](./real-ring-XXXVI.zh.md)。给定奇数
\[
        n_i=2q_i+1\ge3\quad(i=1,2),\qquad D=n_1+n_2\ge8,
        \quad c=(D+2)/2=q_1+q_2+2 .
\]
**不要求** $D$ 大于、等于甚至接近 $d$。在一张有限平展二盖 $V\to U\subset Z$、一份截面 $\sigma:M\to V$ 上读到 $w_i\in H^{n_i}(M,\mathbf Q)$，指 $V\times E$ 上余维 $q_i+1$ 的实际有理代数类经换支反号及椭圆一次投影，沿 $(\sigma,1)$ 拉回给 $w_i\boxtimes\eta$。

**工作手证。** 两份非零读数 $w_1,w_2$ 能在**同一张**二盖和同一截面上取得，当且仅当在 $Z\times B$ 上有一份余维 $c$ 的有理代数循环，其沿 $(\Delta_{\mathbf R},1)$ 限制后的类是
\[
                         (w_1\smile w_2)\boxtimes\eta\boxtimes\eta .       \tag{1}
\]
充分性中，盖可以取连通，且由实点上一致任意近一的复值函数 $P$ 开平方给出。必要性仍允许盖分裂。

必要性直接把 W1650 的乘法停在积分之前。按两份 $V\times E$ 循环先拉到 $V\times E^2$ 再相乘，沿盖推前除二，取闭包并做两次椭圆一次投影，因双负为正即得 (1)，换序的负号可乘回去。以下证明充分性。

## 一、共同实零集不再要求是一族环面

沿主册 W1577、W1595，用奇球面得到光滑半代数映射
\[
            g_i=(a_i,b_i,u_i):M\to S^{n_i}
                    \subset\mathbf R^2\times\mathbf C^{q_i},\qquad
                     g_i^*\sigma_{n_i}=h_i w_i,\quad h_i>0.
\]
理由同 W1595，源的形式性和单连通性已够，靶为奇球时任一有理奇次类的平方自动为零，故定义上同调环同态。取一般小旋转使各自和两者同时都横截标准坐标圆。记
\[
         S_i=(u_i=0),\quad S=S_1\cap S_2,\qquad
         \xi_i=(a_i,b_i)/|(a_i,b_i)| \quad\text{在 }S_i\text{ 邻域}.
\]
若 $S$ 非空，实维 $2d-D+2$。可在统一小管用 $(s,u_1,u_2)$ 作坐标，$s\in S$ 为管投影，法向按有序复标架定向。取光滑半代数投影即可，例如由固定欧氏嵌入的最近点投影再配上 $u_1,u_2$，微分沿零集可逆。

在 $S$ 上用第三十七份的标记
\[
           \theta(s)=(\theta_*(\xi_1(s)),\theta_*(\xi_2(s))).
\]
记 $\Gamma$ 是该标记在 $M\times B$ 中的图。仍有一条完整的有理式
\[
                    [\Gamma]=\pm 4 h_1 h_2\,
                             (w_1 w_2)\boxtimes\eta\boxtimes\eta .       \tag{2}
\]
这次不能逐个连通分量将 $S$ 缩到一点。证明如下。用椭圆端的任意两份类 $\lambda_1,\lambda_2$ 收缩图类，读到
\[
             \pm(i_{1,*}\theta_1^*\lambda_1)
                        (i_{2,*}\theta_2^*\lambda_2),\qquad
                      i_j:S_j\hookrightarrow M ,
\]
因为两标记都沿各自 $S_i$ 定义、且交横截。这里 $\theta_i=\theta_*(\xi_i)$。若一份 $\lambda_i$ 次数为二，则沿圈拉回为零。若为零次，则 $i_{i,*}1=0$，因为 $S_i$ 由平凡复丛的全局截面横截切出。两次均为一时，各自按之前的球面 Gysin 给出
\[
                     \pm 2h_i\left(\int_{C_4}\lambda_i\right) w_i .
\]
故只剩双一次且得 (2)。特别 $S$ 为空时 (1) 必为零类，此时可直接用第四十份的不交拼接。

## 二、整 $K$ 处理只需要总类

对 (1) 用 Adams 插值清分母，乘上 (2) 的整数，得秩零整代数虚类 $\alpha$，沿 $M\times B$ 的陈特征为 $b[\Gamma]$，$b>0$ 为一固定整数。即使右端为零，也允许直接用零类。令 $\mathfrak b$ 为整张图的法球 Bott 类延零。其法丛坐标为 $u_1,u_2$ 及两枚椭圆平移坐标，故沿 $S$ 平凡，带支撑类来自单独法球，普通陈特征恰为 $[\Gamma]$。由有限复形 $M\times B$ 的拓扑 $K^0$ 挠指数 $t$ 得
\[
                              t\alpha=tb\,\mathfrak b .
\]
选固定正整数 $m$ 使 $(c-1)!\,tb\mid m^2$。有一枚整代数虚类沿 $M\times B$ 限制为
\[
                         (-1)^{c-1}\frac{m^2}{(c-1)!}\,\mathfrak b,
\]
即取 $\alpha$ 的相应整数倍。此处只采用总的 $\mathfrak b$，未逐分量取 $\Gamma$ 的代数代表。

以下用[下一份](./real-ring-XLIV.zh.md)的两条带标记除子恢复曲面方向全纯性。关键是利用整份光滑管模型经实二维坐标下降，不能继续用旧页的 $7<2c$ 直接比较 $S\times B$ 上的截面。
