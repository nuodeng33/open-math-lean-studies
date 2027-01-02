# 不用半稳定换底的双端限制。允许全部孤立超曲面奇点

这次不指定二次型。设 $f:X\to B$ 由光滑复射影 $m=d+1$ 维簇满到光滑连通射影曲线，$d\ge2$。一般光滑纤维 $X_t$ 满足 Lefschetz 标准猜想 $B$。在 $o$ 上纤维 $Y$ 约化，至多有限个孤立奇点，任取每处坏点之外同构的射影解消
$$
          D\xrightarrow{p_0}Y\hookrightarrow X,\qquad p:D\to X.
$$
记 $Q$ 为例外集，$D^\circ=D-Q\simeq Y_{\rm sm}$。本页不要求 $Q$ 本身光滑。对 $k<d$ 记
$$
 \begin{gathered}
 V=H^k(D),\quad V'=H^{2d-k}(D),\quad
 E_k=\ker[V\to H^k(D^\circ)],\qquad
 U=p_0^*H^k(Y),\\
 H=c_1(\text{原射影 }X\text{ 的丰沛丛}),\qquad
 M=p^*H^{d-k}\cup-:V\to V'.
 \end{gathered}
$$
$k=d-1$ 时设
$$
               A_o=\operatorname{im}
                    (H^{m}_Y(X)\to H^{m}(X)),\qquad C_k=p^* A_o .
$$
$k<d-1$ 时令 $C_k=0$。全用有理系数。所谓 $E_k^\perp$ 指在 $V'$ 中的配对零化子。

**工作定理。** 有
$$
       E_k^\perp=MU\oplus C_k,\qquad
             p^*:A_o/(A_o\cap A_o^\perp)\xrightarrow{\sim}C_{d-1}.
\tag{1}
$$
这里必须除去根基。例如平滑常值族中从底点乘来的类可以在 $A_o$ 中非零而限制为零。存在对称的实际对应 $\Gamma_k\in\mathrm{CH}^{k}(D^2)$，它在 $E_k^\perp$ 上给出的型根基恰为 $C_k$。

## 一　两个端点及中央增量

$E_k$ 由 $Q$ 的同调给出。因此其零化子是 $V'$ 在 $Q$ 上限制的核，按修改正合列正为 $p_0^* H^{2d-k}(Y)$。对 $k<d$，$H^k(Y)\to H^k(X_t)$ 为同构，因为消失上同调只在 $d$ 次，见 [Maxim 例 5.2](https://people.math.wisc.edu/~lmaxim/hypersurface.pdf#page=12)。故 $H^{d-k} H^k(Y)$ 在 $H^{2d-k}(Y)$ 内给一份同构到附近纤维的整份互补次数。其在 $D$ 上对应于 $MU$，与 $U$ 的配对由附近硬 Lefschetz 非退化，见 308 第三节同一积分论证。

$k<d-1$ 时再无别的项。$k=d-1$ 时，中央 $H^m(Y)$ 向附近纤维的专门化核在原总空间上正由带支撑的映射给出：
$$
        H^m_Y(X)\longrightarrow H^m(Y).
$$
这是 208 第二节的 [分解定理](https://arxiv.org/abs/0712.0349) 论证。在小盘上取任一分裂，非点项茎单入邻近，点项的余茎到茎为恒等，故核等于上式像。由切除，该映射经 $A_o$，其在 $H^m(Y)$ 中的像纯重 $m$。按修改正合列，$H^m(Y)\to H^m(D)$ 的核来自 $H^{m-1}(Q)$，权至多 $m-1$，故在这一像上单射。由此得 (1) 的直和部分。

另一方面 $A_o$ 在 $H^m(X)$ 中的对偶同调空间等于 $H_m(Y)$ 的像。这一像由 $H_m(D)$ 推前已满：由权严格性可先取 $H_m(Y)$ 的最低权，修改正合列的下一项 $H_{m-1}(Q)$ 权至少 $1-m$，故最低权从 $D$ 取得。所以
$$
            A_o=p_*H^{d-1}(D).
$$
由投影公式，在 $A_o$ 上 $p^*$ 的核恰为该空间交型的根基。这证明 (1) 余下部分。特别在临界档还有
$$
                    C_{d-1}=p^*p_*H^{d-1}(D).
$$

## 二　直接提起特殊纤维对应

如 308 第一节，先将很一般光滑纤维上的 $H^{d-k}$ 的逆按有限迹铺到一份稠密开部，并可取对称。直接在 $X\times_B X$ 取逐项闭包 $\Delta$。它的维数是 $2d+1-k$。用底点 $o$ 的 Cartier 特化得到
$$
                       \Delta_o\in \mathrm{CH}_{2d-k}(Y\times Y).
$$
把这张循环有理提升到 $D\times D$，即逐分量在逆像中取支配分量再切到泛有限，按次数归一。仍可取对称，记所得为 $\Gamma_k$。

对任意 $u,v\in U$，直接在 $\Delta$ 上积分，得
$$
                \langle M v,\Gamma_{k,*} M u\rangle
                               =\langle M v,u\rangle .
\tag{2}
$$
确实从 $H^k(Y)$ 取原像，沿小盘提升、用附近纤维的逆，再向中央取带重数的极限；中央的积分只读取 $\Delta_o$，可用任何上述提升。参照 308 第三节，完全不必在 $Y^2$ 上预设对应环。

## 三　从带支撑配对消去混合块

只看 $k=d-1$。给 $w\in A_o$，有
$$
       \bigl(\Gamma_{k,*}p^*w\bigr)|_{D^\circ}
                          =\bigl(\Delta_*w\bigr)|_{Y_{\rm sm}} ,
\tag{3}
$$
右边把 $\Delta$ 推到绝对 $X^2$ 作对应，次数下降二。

为证此式，在第二端只用原总空间去掉中央的奇点。$Y_{\rm sm}$ 此时是光滑 Cartier 除子。把 $\Delta_*w$ 限到它，按对适当推前的 Gysin 交换，等于将 $\Delta$ 沿第二端切中央，再与第一端的 $w$ 作帽积，推到 $Y_{\rm sm}$ 后用对偶。因 $\Delta$ 在相对积内，切割所用的函数恰是底参数，这份交就是 $\Delta_o$ 在 $Y\times Y_{\rm sm}$ 的限制。将 $\Delta_o$ 换为 $\Gamma_k$ 的推前，投影公式即得 (3)。整个计算也可用 Borel–Moore 同调，第一端的 $Y$ 无须光滑。

因 $w$ 由中央支撑给出而 $\Delta$ 保底，$\Delta_*w$ 仍由中央支撑给出。其在 $Y_{\rm sm}$ 的限制是 Gysin 后的自交，为零，因纤维法线平凡。故 $\Gamma_{k,*}C_k\subset E_k$。与 (2) 及对称性合用，给出 $E_k^\perp$ 上根基恰为 $C_k$，得证。

这也给 308 式 (2) 的另一证法，只用原相对积的极限和带支撑类。在更一般的孤立奇点上不用预先找到半稳定模型。
