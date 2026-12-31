# 厚化检验 XV　奇异成员对各个 Hodge 型的原始检测门槛

从 [第 15 份](./15-singular-forms.zh.md)和[第 16 份](./16-no-detection.zh.md) 的环境留数论证可以得到如下分型结论。仍是手证。设 $X$ 为光滑连通复射影簇，$\dim X=n\ge2$，$L$ 很丰沛，$\ell=c_1(L)$。取 $1\le u,v\le n-1$，$k=u+v\ge n$，记
$$
           P^{u,v}_{\rm top}=\ker(\ell:H^{u,v}(X)\to H^{u+1,v+1}(X)),
                 \qquad q=\max(u,v).
$$
$k=n$ 时这是通常本原的对应型，$k>n$ 时指每条 Lefschetz 链的末端。固定 $0<\varepsilon<1$，$d$ 充分大。设任意不可约代数族 $T\to|L^d|$ 的像闭包余维满足
$$
                      c\le(1-\varepsilon)d^q/q! .
$$
则在 $T$ 的一般成员上，有
$$
                    P^{u,v}_{\rm top}\longrightarrow H^k(B_t,\mathbb C)
                                   \quad\text{为零}.                  \tag{1}
$$
这里允许 $B_t$ 奇异，不要求该 $(u,v)$ 份含有有理类。极端型 $u=n$ 或 $v=n$ 在解消的维数上已自动消失。

于是给定 $n\le k\le 2n$，若
$$
                 c\le(1-\varepsilon)\frac{d^{\lceil k/2\rceil}}
                                              {\lceil k/2\rceil!},
$$
则一般成员满足精确等式
$$
 \ker(H^k(X,\mathbb Q)\to H^k(B_t,\mathbb Q))
            =\ker(\ell:H^k(X,\mathbb Q)\to H^{k+2}(X,\mathbb Q)).        \tag{2}
$$
一向由 (1) 与有限个型同时取一般点，反向由限制后与 $[B_t]$ 帽积再推前即 $d\ell$。因此一般奇异成员在这些次数上的环境读数与光滑成员相同。$n=2p,\ k=n$ 时，其全部中间同调向环境的推前在对偶下恰为 $\ell H^{n-2}(X,\mathbb Q)$。

## 一　任意所需次数上的环境留数

沿第 15 份取 $E,b,W,\tau,M_r$。其证明给
$$
    H^q(X,M_r)=0,\quad
    1\le q\le n-1,\quad c\le(1-\varepsilon)d^q/q!,
$$
$r$ 仍是固定的非负数。逐次切片取环境维数 $a=n-q+i$，控制 $H^i$，终点维数是 $n-q+1\ge2$。当 $q=n-1$ 时终点为曲面，证明 $H^2(M_{r+1}(l))=0$ 先用一次一般曲线切片。需把第 15 份的 (3) 在此处延伸到曲线且参数余维为零。这里 [Otwinowska 命题 1.2、第 1.3.5 节](https://arxiv.org/pdf/math/0403150#page=8) 明确包含 $N=0,q'=-1$，即曲线上的零次消失，对偶正是所需的一次消失。甚至只需 $l=0$，因为在曲线上正扭限制商为有限支撑，$H^1$ 向更高扭满射。若计入仿射微分像与 $W$ 的一维差，固定余量同样吸收。其余归纳与第 15 份相同。

## 二　从楔入全部参数微分到解消纤维

按共轭只需 $v=q$。将 $T$ 缩到光滑且微分像余维为 $c$ 的开部。按第 16 份，总关联沿一般纤维的奇点恰是纤维奇点。$W$ 全部方程在这些点为零，故奇点集维数至多 $q-1\le n-2$。特别 $B_t$ 约化，各解消分量在光滑处都有稠密开部。设 $\widetilde{\mathcal B}\to T$ 是缩小底后取得的总解消族，$f:\widetilde B_t\to X$ 为纤维上的映射。

固定 $\beta\in P^{u,q}_{\rm top}$，$\nu$ 为 $s=\dim T$ 的一份非零顶微分，取 $r=n-u-1$。此时第 16 份的 $J$ 由
$$
 \Lambda^{u+s}E|_{B_t}\xrightarrow{\tau\wedge}
                 \Lambda^{u+s+1} E(B_t)|_{B_t}
$$
的像给出。$H^q(M_r)=0$ 使 $H^q(J)$ 的连接单射。$\beta\wedge\nu$ 所给类的连接为 $\pm d\ell\beta\wedge\nu=0$，故其在 $J$ 中为零，按稠密光滑处的因子分解得
$$
        f^*\beta\wedge\nu=0
        \quad\text{于 }H^q(\widetilde B_t,
               \Omega^{u+s}_{\widetilde{\mathcal B}}|_{\widetilde B_t}).
$$

倘若 $f^*\beta\ne0$，取相对丰沛类 $h$。用 $h^{k-(n-1)}$ 的硬 Lefschetz 同构，取 $f^*\bar\beta$ 的逆像并对本原分量调极化符号。这给出 $\widetilde B_t$ 上一份
$(n-1-u,n-1-q)$ 型的单值不变类，与 $f^*\beta$ 有非零配对。其单值不变性来自原类、相对丰沛类及相应 Lefschetz 分解均与运输相容，非零性来自 Hodge–Riemann 关系。用整体不变圈定理将它延到总解消的光滑射影紧化，再取相应 Hodge 分量。相乘并沿纤维积分，正如第 16 份，参数顶形式消去延伸中的额外底微分，得到非零配对乘 $\nu$ 为零，矛盾。

## 三　高维奇点集不能只用维数去掉

此处 $2(q-1)$ 可以不小于 $k$。补充以下一般事实。若 $D$ 是任意复射影簇，$h:\widetilde D\to D$ 为各分量射影解消的并，则
$$
      \ker(H^k(D,\mathbb Q)\to H^k(\widetilde D,\mathbb Q))
                      \quad\text{权至多 }k-1.                         \tag{3}
$$
可用闭覆盖与解消的正合列按维数归纳。设 $Z$ 是 $h$ 不为同构的闭集，取约化，$\dim Z<\dim D$。若 $a$ 在 $\widetilde D$ 上为零，则它在 $Z$ 的任一分量解消 $Z_i'$ 上也为零。确实 $\widetilde D\times_D Z_i'\to Z_i'$ 适当满，取一般有限多截面再解消，得到光滑射影 $R_i\to Z_i'$ 泛有限满射。其有理拉回单射，由推拉为次数可知。$a$ 拉到 $R_i$ 时已经经过 $\widetilde D$，故为零。由归纳，核在 $H^k(Z)$ 的像权至多 $k-1$。再由
$$
       H^{k-1}(h^{-1}Z)\to H^k(D)
                    \to H^k(\widetilde D)\oplus H^k(Z)
$$
正合，左端因适当也权至多 $k-1$。这即为 (3)。此正合列来自适当修改在开部为同构及相对对上同调的识别，所有箭头相容混合霍奇结构。

从光滑射影 $X$ 来的上同调像是纯权 $k$ 的有理子结构，其复化与 (3) 的复化相交为零。因此解消上已零给出 (1)。对极端型同样适用，这完成证明。
