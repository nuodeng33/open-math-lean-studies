# 在一个固定乘积上强迫每条本原闭路非平凡 I　无需标准猜想的代数对应

**工作手证，等待独立复核。** 这个构造对任意光滑连通复射影 $X$ 和任意中次本原向量成立。不要求事先知道哪一条是代数方向。它把 W1186 对单张截面的未决问题推进到附加一个固定、通常很大的光滑射影因子。不能省略这个因子。下页说明实际的代数穿孔、位移和下降的缺口。

## 一　输入与结论

设 $\dim X=M=2n$，$Y\subset X$ 为任意光滑很丰沛除子，记 $r=i^*:H^*(X,\mathbb Q)\to H^*(Y,\mathbb Q)$。以下所有次数按普通 Betti 上同调。令
$$
    U=\operatorname{im}r,\qquad e=\dim U^{\rm even},\qquad
    o=\dim U^{\rm odd},\qquad k=(e+1)(o+1),\qquad
    P=\ker(r|_{H^M(X)}).
$$
取 $k-1$ 枚同一完整线性系内的光滑成员 $Y_1,\ldots,Y_{k-1}$，与所取 $Y$ 一同一般位置。定义
$$
                A=X^k\times Y_1\times\cdots\times Y_{k-1}
                                   \times\mathbb P^{k-1},
                \qquad a=\dim A=(2k-1)M .
$$
存在一份显式的整代数循环 $W\in Z^{kM}(A\times X)$，由有限多份光滑子簇以符号相加，具有
$$
 \boxed{\quad
   (\operatorname{id}\times i)^*[W]=0\ \text{于 } H^{2kM}(A\times Y),\qquad
   W_*:H^a(A)\twoheadrightarrow P .
   \quad}                                                               \tag{1}
$$
第二式记
$$
              W_*(\beta)=\operatorname{pr}_{X*}
                                 ([W]\cup\operatorname{pr}_A^*\beta).
$$
$2kM-a=M$，首式保证第二式的像落入 $P$。关键是从实际代数对应得到整个本原群为像，未在 $X\times X$ 上预设本原投影的代数性。$\mathbb P^{k-1}$ 只为调整中次维数。

## 二　写出全部图像

把 $k$ 个格子排成 $e+1$ 行、$o+1$ 列的矩形，按行编号，右下格编号 $k$。令 $R,C\subset\mathfrak S_k$ 为行内、列内的排列群。取算子
$$
               D=\sum_{\pi\in C,\rho\in R}\operatorname{sgn}(\pi)
                                             P_\pi P_\rho ,
$$
$P_\sigma$ 将原第 $j$ 格送到第 $\sigma(j)$ 格，对奇次向量采用 Koszul 符号。这是先行对称再列反对称的 Young 算子。由 [Deligne《Catégories tensorielles》1.9](https://ncatlab.org/nlab/files/DeligneTensorCategories02.pdf#page=8) 的超向量空间钩形准则，$D$ 在 $U^{\otimes k}$ 上为零。也可参看 [Mazza, Schur functors and motives](https://arxiv.org/pdf/1010.3932#page=3)。这里只有普通有理上同调按奇偶分次，不在 Chow 动机中使用 Schur 消失。

在
$$
           X^k\times (Y_1\times\cdots\times Y_{k-1}\times X)
                      \times\mathbb P^{k-1}
$$
中，对 $\sigma\in\mathfrak S_k$ 取实际子簇 $W_\sigma$，条件为
$$
              x_j=y_{\sigma(j)}\quad(1\le j\le k).
$$
这里 $y_i\in Y_i$ 用包含视为 $X$ 的点，$y_k\in X$，射影空间坐标自由。其维数为 $(k-1)(M-1)+M+(k-1)=kM$。把直积重排回 $A\times X$，置
$$
                      W=\sum_{\pi,\rho}\operatorname{sgn}(\pi)
                                                              W_{\pi\rho}.
$$
每个图像与 $A\times Y$ 横截。取截面时末格也限制在 $Y$，得到 $B_\sigma$。

## 三　为什么截面同调类为零

任意两份光滑成员的 $r_j:H^*(X)\to H^*(Y_j)$ 有相同的核。可沿光滑参数底的路径平行移动，各限制来自同一份整体环境类，因而相容。于是 $r_j$ 均通过 $U$ 分解。

先略去自由的射影空间，令 $T=Y_1\times\cdots\times Y_{k-1}\times Y$。图像和在 $X^k\times T$ 中的上同调类对应于
$$
 H^*(X)^{\otimes k}\xrightarrow{D}H^*(X)^{\otimes k}
                   \xrightarrow{\,r_1\otimes\cdots\otimes r_k\,}H^*(T).
$$
这是将 $X^k$ 上的类拉回图像后沿图的同构投到 $T$，故排列的符号正好是分次张量的符号。由自然性，上式通过 $U^{\otimes k}$ 上同一 Young 算子，故为零。Künneth 与 Poincaré 对偶将 $X^k\times T$ 的这份类单射地识别为相应的全次数算子，所以循环本身的上同调类为零。恢复自由因子只做拉回。第一个结论对任一光滑末格截面成立。

## 四　右下格多放一枚本原输入

选 $U$ 的齐次偶基 $b_1,\ldots,b_e$ 与齐次奇基 $c_1,\ldots,c_o$，取它们在 $X$ 上的同次原像。给定任一 $p\in P$。将前 $e$ 行中第 $i$ 行全部填为 $b_i$，最后一行依次填成 $c_1,\ldots,c_o,p$，填入时用所选原像。令 $T_p\in H^*(X^k)$ 为此齐次外积。对每个格 $j<k$，在 $Y_j$ 上取一份与本格填入的基向量对偶的类 $\eta_j$，即与它配对为一、与其它基向量配对为零。可行性由 $U\hookrightarrow H^*(Y_j)$ 和非退化对偶给出，不要求 $\eta_j$ 代数。若该格次数为 $d_j$，取 $\deg\eta_j=2(M-1)-d_j$。在 $A$ 上置
$$
             \beta_p=T_p\boxtimes \eta_1\boxtimes\cdots
                             \boxtimes\eta_{k-1}\boxtimes u^{k-1},
                \qquad u=c_1(\mathcal O_{\mathbb P^{k-1}}(1)).
$$
次数恰为 $M+2(k-1)(M-1)+2(k-1)=a$。

计算 $W_*(\beta_p)$。任何将 $p$ 送到前 $k-1$ 格的排列项都为零，因为 $p$ 限制为零。剩余各项中，前 $k-1$ 格必须保持每一枚标号的基向量，否则与 $\eta_j$ 的积分为零。前 $e$ 行中的每行都是一份不同的偶向量，末行是另一些两两不同的标号。故列内排列只能是恒等，末行的行内排列也只能是恒等。前 $e$ 行可各任取一个排列，皆为正号且算出的乘积相同。于是除去重排外积与积分次序所致的共同符号，
$$
                       W_*(\beta_p)=\pm ((o+1)!)^e\,p .
$$
$P$ 的一枚非零输入因此绝不会被这些项抵消。式 (1) 得证。这一计算只把 $p$ 放入**检测向量**，定义 $W$ 的所有方程完全不依赖 $p$。
