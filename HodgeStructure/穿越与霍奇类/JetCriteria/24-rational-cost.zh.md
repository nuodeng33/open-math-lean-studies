# 代数参数次数有界时，任意分母与约化挠阶仍不能消掉代价下界

取[第 14 份](./14-unbounded-cost.zh.md)的 $X=\mathbb P^p\times\mathbb P^p$、$\alpha\ne0$ 与厚度。铅笔在数域 $k$ 上一般地选取。把比较放宽为在 $T_t=mB_t$ 上有
$$
 \frac1{\lambda}\operatorname{ch}^-_{p,\mathbb C}([E]-[F])
       =\alpha|_{T_t},\qquad
 [E|_{B_t}]=[F|_{B_t}]\quad\text{于 }K_0(B_t)_\mathbb Q .
$$
$\lambda\in\mathbb Q^\times$ 任取。成本仍只计两份全局生成丛行列式的 $H$ 次数之和，不计 $\lambda$ 也不计约化等式所需的清分母整数。任何有理虚类清一次表示分母后均可这样写。最小值记为 $b_{\rm rat}(t)$。

**手证结论。** 对每个代数参数，$b_{\rm rat}(t)$ 有限。对每个固定的 $\delta,C$，
$$
 \boxed{
 \#\{t\in U(\overline{\mathbb Q}):
        [k(t):k]\le\delta,\quad b_{\rm rat}(t)\le C\}<\infty .
 }
$$
特别地，沿任意互异的 $k$ 有理光滑参数，代价趋于无穷。去掉约化条件则整个铅笔仍有一份固定整表示。这次没有去掉参数次数上界。

## 1　只用一份固定的算术扩张

[第 23 份](./23-family-class.zh.md)给出的 $\kappa_\ell$ 属于 $H^1_{\rm et}(U,V_\ell)$，几何限制非零。将它写成连续表示的扩张
$$
 0\to V_\ell\to \mathcal E_\ell\to\mathbb Q_\ell\to0.
$$
这里可按光滑连通底上的 lisse 层与连续基本群表示的对应，或者直接用一次连续上同调。其像紧，选不变格后得到整 $\ell$ 进表示。

本例因 $H^{n-1}(X)=0$，中间上同调全是消失部分，奇次且非零。取一般 Lefschetz 铅笔使其几何像在 $\operatorname{Sp}(V_\ell)$ 中开，见 [Milne 第 32.3–32.6 定理](https://www.jmilne.org/math/CourseNotes/LEC.pdf#page=190)。也可选取判别式补上一条基本群满射的一般直线，按 Picard–Lefschetz 作用验证。这样的通常一般性条件可在代数数上满足，随后固定一个定义数域。

扩张的几何像的 Lie 代数 $\mathfrak g$ 映到 $\mathfrak{sp}(V_\ell)$ 满射。核为平移空间 $V_\ell$ 中一个稳定子空间，由不可约性只能为零或整个 $V_\ell$。商为完美 Lie 代数，若核非零，则
$[\mathfrak g,V_\ell]=V_\ell$，故无论哪种情况都有 $[\mathfrak g,\mathfrak g]=\mathfrak g$。

## 2　应用一致开像

由 [Cadoret–Tamagawa 一致开像定理 II，定理 1.1](https://webusers.imj-prg.fr/~anna.cadoret/UOI2.pdf#page=2)，对上面这份几何 Lie 代数完美的整 $\ell$ 进表示，在次数至多 $\delta$ 的闭点中，只有有限多个点的算术像不在总体算术像中开。

若某点处 $\kappa_\ell$ 的限制为零，则该点的算术像固定了映到 $1\in\mathbb Q_\ell$ 的一个向量。若像开，则它在总体紧像中有限指数，向量轨道有限，平均后得到总体像的不变向量，仍映到一。这会分裂整个扩张，与几何限制非零矛盾。故第 23 份式 (4) 只可能在上述有限多个例外点发生。

## 3　所有有理表示同时受控

每个代数参数的存在性由第 14 份已知。若成本有界，按该篇第 3 节可先去掉两份丛中的同秩平凡部分，再将表示放入有限多个有限型族。约化虚类有理相等已保证两份丛的整秩相同。所有 Grassmann 簇、相对图空间、拉回丛和铅笔数据均可在数域上定义。

允许 $\lambda$ 作为额外参数，第 23 份第 1 节证明它只取有限多个可能的值。非支配分层只给有限个参数值；在支配分层上的每一个解都给出式 (4)。第 2 节的有限性结论于是适用于全部解。这里并没有从一枚复正规函数的零点集代数性直接推出其全部挠点的有限性。
