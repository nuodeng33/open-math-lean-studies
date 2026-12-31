# 双邻域中的对角读数 IV　保留前两项与后段核，复核一般变形界

本页独立复核主线提出的截断升级。以下是手证。$X$ 光滑连通射影，$n=2p\ge4$，$L$ 很丰沛。设光滑不可约参数空间 $T$ 映入 $|L^d|$ 的光滑成员开部，$Y\subset P=X\times T$ 为相应关联。给定 $mY$ 上一份有理丛差，$m\ge2$，令
$$
                  k=m(p-1)\le n,\qquad r=k+1 .
$$
若参数微分的余维一般地至多 $(1-\varepsilon)d^k/k!$，$\varepsilon>0$ 固定，$d$ 充分大，则每个纤维的普通读数 $j_{Y_t}$ 相同，且落在
$$
                  N^1 H^{n}(X,\mathbb C)\cap H^{p,p}(X).                \tag{1}
$$
不假定这个值是有理的。$p=2,m=3$ 时的条件为 $(1-\varepsilon)d^3/6$，故足以用于第三篇的同一稀疏约束族。

## 一　比较纤维

只需先在微分秩受控的稠密光滑仿射开部上证明。取 $A=\Omega^\bullet_{P/\mathbb C}$，$I=\mathcal O_P(-Y)$，令
$$
 G^j=I^{\max(r-j,0)}A^j,\quad
 D^j=\begin{cases}\widehat G^j&j=0,1,\\\widehat A^j&j\ge2.\end{cases}
$$
这里帽号沿 $Y$ 完成。$F^p\widehat{\mathrm{dR}}_{mY/\mathbb C}$ 自然进入 $D$，因为 $mp\ge r$、$m(p-1)=r-1$。再记 $\mathcal K=\ker(A\to\Omega^\bullet_Y)$。
比较短正合列
$$
 \begin{array}{ccccccccc}
 0&\to&G^{\ge2}&\to&A^{\ge2}&\to&A^{\ge2}/G^{\ge2}&\to&0\\
 &&\downarrow&&\downarrow&&\Vert\\
 0&\to&\widehat G&\to&D&\to&A^{\ge2}/G^{\ge2}&\to&0
 \end{array}
$$
得到
$$
          \operatorname{fib}(A^{\ge2}\to D)
             \simeq\operatorname{fib}(G^{\ge2}\to\widehat G).
$$
两行的商都只含有限阶普通形式，之所以不用断言下行左端为零，是因为 $\dim Y$ 可能远大于 $n$。

沿光滑约化除子 $Y$，自然限制 $\widehat G\to\Omega_Y^{\ge r}$ 是拟同构，可按单方程导出过滤或法向坐标积分验证。$A^{\ge r}\hookrightarrow G^{\ge2}$ 的商在 $2\le j<r$ 是 $I^{r-j}\Omega_P^j$，其余为零，故总次数 $\le n+1$ 消失。因为参数底仿射，负扭只在 $X$ 槽检查，非零项的层上同调次数至少为 $n$。因而比较两个同伦纤维，第 $n+1$ 次给出同构
$$
 \mathbb H^{n+1}(\mathcal K^{\ge r})\simeq
           \mathbb H^{n+1}(\operatorname{fib}(A^{\ge2}\to D)).
$$
左端只遇到形式次数 $j\ge k+1$ 与层次数 $b=n+1-j\le n-k$。由 [Otwinowska 定理 1](https://arxiv.org/pdf/math/0403150#page=2)，其余维界的指数为 $n-b\ge k$，故左端全消失。$b=0$ 在原文允许的范围内。

## 二　保留读数再作支撑

给定丛差投到 $D$ 的实际特征类遂有 $A^{\ge2}$ 上同调原像，忘记截断得 $b\in H^n(P,\mathbb C)$，其在 $Y$ 上为约化丛的陈特征。投到单纤维的 $2\le j\le p$ 次有限商 $\Omega_X^j/I^{p+1-j}$，由 $k\ge p$ 知 $D^1$ 的微分至少消失 $p-1$ 阶。由 $m\ge2$ 知厚化输入低于第 $p$ 次的各项都投到零，于是完全按 W1265 得
$$
    b|_{X\times\{t\}}\in F^p,\qquad
    \operatorname{gr}_F^p b|_{X\times\{t\}}=j_{Y_t}(E_t).
$$
该限制不随 $t$ 变化。联合权严格性允许同时保持 $Y$ 上的值与单纤维上的值而把 $b$ 换到最低权。$d$ 大时像正维，故 W1260 的曲线内定位给 (1)。最后用普通读数的正则性回到所有点。

注意上界随 $k$ 增大只是允许更多参数余维，尚不自动增加支撑层。$k=n$ 若断言任意读数都在 $N^{k-p+1}=N^{p+1}$ 中，非零环境代数类的限制即反驳此说法。$k<n$ 的进一步提高需新的论证。
