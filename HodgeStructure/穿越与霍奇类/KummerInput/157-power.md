# 从秩有界加强到任意高维的显式超线性判别式指数

沿用[第 156 份](./156-rank.md)的几何假设，仍要求单连通、解析紧参数，斜率稳定，且 E 为向量丛。若 $a=\operatorname{rk} E\ge2$，则有统一常数 $c>0$ 使
$$
      \boxed{\quad
         D(E)=\int_{X_s}\bigl(2a c_2(E)-(a-1)c_1(E)^2\bigr)H^{n-2}
                 \ \ge\ c\, a^{1+1/(n-1)} .\quad}                    \tag{1}
$$
例如三维给 $3/2$，四维给 $4/3$。未证明该指数最佳。曲面已由[第 155 份](./155-gap.md)处理，下设 $n\ge3$。

下面给出手证。主要调整是用曲线限制的斜率二阶矩，同时控制负扭的一次上同调维数和消失位置。无需为曲面余下的丛估算一般有界性定理中的常数。

## 一　固定旗上的代价表

记 $B=1+\mathcal E(E)=1+D(E)/a$，大写常数 C 可随行改变，均不依赖 a 或 E。用第 156 份前三节，先在每个参数点附近固定相对嵌入和横截超平面邻域，再取有限覆盖。在选出的光滑旗最下端的曲面 T 上得到
$$
      \sum_i\left(D(Q_i)/a_i+a_i|\eta_i|_H^2\right)\le C B .          \tag{2}
$$
此处 $Q_i$ 是 $E|_T$ 的稳定分次，秩 $a_i$。可同时对 E 和对偶采用同一面 T，因为两个联络有同样的无迹曲率范数。

若 $a\le C_1 B$，则 $a\le C B^{n-1}$ 已成立。否则，取 $C_1$ 为充分大的几何常数。由第 156 份第二、三节，全部例外分次的秩和至多 $CB$，其余为同一条线 M，满足
$$
        a\big|c_1(M)-\theta\big|_H^2\le CB,\qquad
                 \theta=c_1(E|_T)/a.
$$
取 $C_1$ 足够大，格距离保证 M 来自 X 上的线 $\widetilde M$，且上述对偶步骤选出的重复线只能是 $M^{-1}$。令 $A=E\otimes\widetilde M^{-1}$。记 $A_2=A|_T$ 的**例外**稳定分次为 F，秩 q。由 (2) 得
$$
       \sum_F B_F\le C B,\qquad
       B_F=q+\frac{D(F)}q+q\left|\frac{c_1(F)}q\right|_H^2.            \tag{3}
$$
未列者全是 $\mathcal O_T$。对 $A_2^\vee$ 也有对偶对应的估计，使用 $E^\vee$ 自己的过滤，无需逐项对偶原过滤。

## 二　一条曲线上的联合估计

在 T 上记 $W=A_2$，对偶情形相同。可取一条光滑连通 $C_0\in|H|$ 避开全部分次的不局部自由处，使下列估计同时成立。

* 对每份 $F|_{C_0}$，记其 Harder–Narasimhan 分次的秩和斜率为 $p,\lambda$。则
$$
             \sum_F\sum_{p,\lambda}p(1+\lambda^2)\le C B .           \tag{4}
$$
* 对 $W|_{C_0}$，记相应秩和斜率为 $p',\lambda'$。则
$$
                      \sum_{p',\lambda'}p'(\lambda')^2\le C B .     \tag{5}
$$

确实各 $F^{\vee\vee}$ 稳定，其 Hermite–Einstein 联络的无迹能量至多 $4\pi^2 D(F)/q$。在同一份 T 上把这些能量密度与第 156 份第一节的 $|F_0|^2$ 相加，对超平面曲线一起平均。总积分由 (3) 和该节式 (1) 至多为 $CB$，故一条光滑一般曲线可使限制后的和仍至多 $CB$。对每份用第 156 份第二节的嵌套正交投影估计，得斜率关于均值的加权平方离差之和至多 $CB$。由 (3) 各 F 的斜率均值平方乘秩之和至多 $CB$，给出 (4)。对 W 直接用 E 的无迹曲率及同一估计，再用 $a|c_1(M)-\theta|_H^2\le CB$，给出 (5)。曲线 $C_0$ 的属和 H 在其上的次数都是几何常数。

以后 $K_T$ 为典范线。对曲线上任一秩 p、斜率 $\lambda$ 的半稳定丛 J，
$$
         h^0(J)\le p\max(0,1+\lambda),\qquad
         h^1(J)\le p\max(0,2g(C_0)-1-\lambda).
$$
首式用负斜率无截面及减去 $\lfloor\lambda\rfloor+1$ 个点，次式用对偶。对有过滤的丛，可逐层取和。记 $h=H^2$，则对固定实常数 d，两个和
$$
         \sum_{l\ge0}\max(0,d\pm\lambda-lh)
$$
都至多为 $C_d(1+\lambda^2)$。因此 (4) 同时给
$$
 \sum_F\sum_{l\ge0}
   \left[
      h^0\big(C_0,F|_{C_0}(-lH)\big)
      +h^0\big(C_0,(F^\vee K_T)|_{C_0}(-lH)\big)
   \right]\le C B .                                                 \tag{6}
$$
这里及下文 $F^\vee K_T$ 表示张量积。

## 三　整张曲面上的一次上同调高度

由超平面正合列反复降扭，直到负高扭无截面，(6) 给
$$
               \sum_F (h^0(F)+h^2(F))\le CB .
$$
第二项用 Serre 对偶。Riemann–Roch 给
$$
       \chi(F)=q\chi(\mathcal O_T)-\tfrac12 c_1(F)\cdot K_T
                          +\frac{c_1(F)^2-D(F)}{2q} .
$$
故由 (3) 得 $\sum_F|\chi(F)|\le CB$，于是 $\sum_F h^1(F)\le CB$。

* 由平凡商的 $h^1=0$ 及其 $h^0=1$，重复使用正合列或用 Euler 示性数，得到
$$
                     h^0(T,W)\ge a-CB .                            \tag{7}
$$
具体地，$\chi(W)=a\chi(\mathcal O_T)+O(B)$，$h^2(W)\le ap_g+CB$，且 $\chi(\mathcal O_T)=1+p_g$。
* 对任一 $k\ge1$，有 $H^1(T,\mathcal O_T(-kH))=0$，由 Serre 对偶及 Kodaira 消失。对例外商用
$$
                0\to F(-kH)\to F(-(k-1)H)\to F|_{C_0}(-(k-1)H)\to0 .
$$
从 $\sum_F h^1(F)\le CB$ 出发，逐级递推，再用 (6) 中的第一项，即得 $\sum_F h^1(F(-kH))\le CB$。故令 $B'=W^\vee K_T$，由 Serre 对偶
$$
            h^1(T,B'(kH))=h^1(T,W(-kH))\le CB\qquad(k\ge1).        \tag{8}
$$

## 四　消失位置只有能量的一次量级

设 $b_k=h^1(T,B'(kH))$。由 (5)，$W|_{C_0}$ 的最大斜率至多 $C\sqrt B$。所以存在 $k_0\le C\sqrt B$，对所有 $k\ge k_0$ 有
$$
                     H^1(C_0,B'|_{C_0}((k-1)H))=0 .
$$
确实伴随公式及 Serre 对偶给该群的对偶为 $H^0(C_0,W|_{C_0}((2-k)H))$，可令 $k_0=3+\lceil C'\sqrt B\rceil$ 使最大斜率严格为负。由正合列 $b_{k-1}\ge b_k$。

更关键的是，对 $k\ge k_0$，
$$
                         b_{k-1}=b_k\quad\Longrightarrow\quad b_k=0 .
$$
确实等号给 $B'(kH)$ 到曲线的截面限制满射。在 $C_0$ 上取从 T 来的 $H|_{C_0}$ 的无基点铅笔。张铅笔正合列以 $B'|_{C_0}(kH)$，左项的一次上同调已经为零，故铅笔与本次曲线截面的乘积张成全部下次曲线截面。这些截面便全可提升到 T。重复下去，限制一直满射，$b_k=b_{k+1}=\cdots$。由 Serre 消失，常数只能是零。

取 $k_0\ge2$。由 (8) 及非负整数的严格下降，得
$$
                    h^1(T,W(-kH))=0\qquad(k\ge CB).                \tag{9}
$$
从曲面出发的控制量现在都显式地至多线性。

## 五　逐级求和

沿用第 156 份第五节的光滑完全交旗，$X_2=T$，$X_n=X$。由 (8)、(9) 与该节的迭代式，
$$
          h^1(X_j,A_j(-kH))\le C B^{j-1}\quad(k\ge1),
           \qquad h^1(X_j,A_j(-kH))=0\quad(k\ge CB).
$$
因为每升一维只多求至多 $CB$ 项的和。由 (7) 及该节最后的截面提升不等式，在 X 上仍得
$$
                     h^0(X,A)\ge a-CB^{n-1}
$$
对偶也一样。两丛稳定且至少一者斜率非正，故 $a\le CB^{n-1}$。

最后去掉 B 中的常数一。若 $\mathcal E(E)\ge1$ 则 $B\le2\mathcal E(E)$。反之秩已经有界。$D(E)$ 是正整数，因为若零则无迹曲率为零，诱导的自同态丛平坦，在单连通空间上全纯平凡，与稳定性和 $a>1$ 矛盾。所以在后一种情形 $\mathcal E(E)$ 也有一致正下界。合并即得 (1)。
