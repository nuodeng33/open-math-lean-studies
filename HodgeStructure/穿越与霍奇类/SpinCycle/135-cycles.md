# 135　整循环的稳定实现与相邻两秩

设 X 为任意光滑连通复射影簇，维数 $d\ge2$。任取充足线丛 L，记 $h=c_1(L)$。固定 $2\le k\le d$，给定有限批整 Chow 类 $\beta_i\in CH^k(X)$，允许带负号或有挠。稳定均指相对于 L 的斜率稳定。下面的等式在**整 Chow 群**成立。

* **共同基准。** 存在秩 d 的稳定向量丛 $E_0,E_1,\dots,E_m$，行列式平凡，任意不同下标的 $E_i\otimes E_j^\vee$ 也稳定。所有 $j<k$ 次陈类相同，且
$$
                   c_k(E_i)-c_k(E_0)=(k-1)!\,\beta_i .
$$
  基准 $E_0$ 的所有陈类都在 $\mathbb Z[h]$ 内。
* **单个实现。** 若 k 是奇数，可以分别取一份秩 $d(d+1)$ 的稳定向量丛 $W_i$，行列式平凡，满足
$$
             c_k(W_i)=(k-1)!\,\beta_i .
$$
  这些丛全部较低次陈类相同，在 $\mathbb Z[h^2]$ 内。特别地低于 k 的所有奇次陈类精确消失。$k=3$ 时系数是二，无额外的维数或秩倍数。

两种结论的秩只依赖维数，容许较低偶次陈类随输入量级变大。[136](./136-sharp.md)核对这里的普遍整数系数。下面从[134](./134-kernels.md)的稳定满射核直接构造。

## 一　首个不消失的次数

在 $K_0(X)$ 上用支撑余维过滤 $F^k$，即由支撑余维至少 k 的凝聚层类生成。X 光滑射影，凝聚层可取有限向量丛分解。对每个 $\beta=\sum_Z n_Z[Z]$ 选定一个实际循环代表，记
$$
                  \xi(\beta)=\sum_Z n_Z[\mathcal O_Z]\in F^k .
$$
不要求此提升只依赖有理等价类。首项公式为
$$
     c_j(\xi)=0\quad (0<j<k),\qquad
     c_k(\xi)=(-1)^{k-1}(k-1)!\,\beta .                       \tag{1}
$$

可用 Fulton《Intersection Theory》定理 15.3 与例 15.3.6，参看 [Navarro Garmendia 与 Navarro Garmendia，第 10 页](https://arxiv.org/pdf/2611.41681#page=10)。本情形也有短证。单个整子簇 Z 在补集上给零。Chow 局部化先给低次消失，又给 $c_k([\mathcal O_Z])=m[Z]$，其中 m 是整数，因为 Z 的最高维循环群由自身生成。对 $\chi(\mathcal O_Z\otimes L^t)$ 比较 Hilbert 多项式与 X 上有理 Riemann–Roch 的 $t^{d-k}$ 项。牛顿公式给首项 $\operatorname{ch}_k=(-1)^{k-1}c_k/(k-1)!$，而 $\deg_L Z>0$，故该整数 m 只能为 $(-1)^{k-1}(k-1)!$。取总陈类的乘积和逆便得 (1)。同样用局部化可知 $F^{k+1}$ 的元素不影响直到 k 次的任何陈类。

以下所有 $\equiv$ 都指模 $F^{k+1}$。若 V 是任意虚向量丛，则
$$
      V\,\xi\equiv\operatorname{rk}(V)\,\xi,\qquad
      \xi^\vee\equiv(-1)^k\xi .                              \tag{2}
$$
第一式在每个 Z 的稠密开部平凡化实际向量丛。第二式在 Z 的稠密光滑开部用 Koszul 分解取导出对偶，只有第 k 次 Ext，且为线丛。余项都支撑在更高余维。特别是 $\xi\,\xi^\vee\equiv0$。这里可逐项对 $[\mathcal O_Z]$ 使用 (2)，乘积允许负号。

## 二　把所有背景换成同一件平凡丛

取 $\xi_0=0$，每个 $\xi_i=\xi(\beta_i)$。先用向量丛的差表示每个类，再把所有负项取直和，补齐每个正项，得到
$$
                  \xi_i=[P_i]-[G],\qquad P_0=G.
$$
各正项和 G 同秩、同一行列式，因为秩差和一陈类均零。可以共同直和一份平凡线，使秩非零。选 a 正且足够大使 $G^\vee(a)$ 由 q 枚截面生成，取对偶并扭转，得
$$
             0\longrightarrow G\longrightarrow (L^a)^{\oplus q}
                      \longrightarrow Q\longrightarrow0 .
$$
Q 局部自由。置 $F_i=(P_i\oplus Q)(-a)$。各 $F_i$ 秩 q，行列式平凡，而且
$$
       [F_i]=q[\mathcal O_X]+\xi_i L^{-a}.                    \tag{3}
$$
$F_0$ 不必作为丛平凡，其 K 类已精确等于平凡丛。也可以直接把 $F_0$ 换成平凡丛。

每个 i 可选用任意有限多个 $r\ge d$，每次取 $H_{i,r}=F_i\oplus\mathcal O_X^{q(r-1)}$。应用 [134](./134-kernels.md) 至全部不同位置，取同一个充分大的 t，得到稳定丛
$$
   U_{i,r}=\ker(\mathcal O_X^{(q+1)r}\twoheadrightarrow H_{i,r}(t))\otimes L^{qt}.
$$
其秩为 r，行列式平凡，不同位置的对偶张量稳定。由 (3) 有**精确**公式
$$
  [U_{i,r}]=r A-\eta_i,\qquad
  A=(q+1)L^{qt}-q L^{(q+1)t},\qquad
  \eta_i=\xi_i L^{(q+1)t-a}.                                 \tag{4}
$$
A 是秩一虚类，通常不是线丛。它的整个总陈类为
$$
                  c(A)=\frac{(1+qt h)^{q+1}}
                                {(1+(q+1)t h)^q}.
$$
所有形式级数在维数 d 处截断，无须除去挠元。按 (2)，$\eta_i\equiv\xi_i$。

## 三　差值和单件

共同基准结论用 $r=d$。把第一、二节的输入换成 $(-1)^k\beta_i$，记 $E_i=U_{i,d}$。每个差 $[E_i]-[E_0]$ 同余于 $(-1)^{k+1}\xi(\beta_i)$。由 (1) 及总陈类乘法，低次相同，第 k 次之差即所求。基准类是 dA，故其全部陈类都在 $\mathbb Z[h]$ 中。

单个实现用原来的正号输入，置
$$
                  W_i=U_{i,d+1}\otimes U_{i,d}^\vee.
$$
两个位置虽用同一个 $F_i$，满射参数却独立，故第 134 份正好适用。这一步给出真实稳定丛。其虚类满足
$$
\begin{aligned}
   [W_i]&=d(d+1)AA^\vee-d\eta_i A^\vee
                  -(d+1)A\eta_i^\vee+\eta_i\eta_i^\vee\\
         &\equiv d(d+1)AA^\vee-\big(d+(-1)^k(d+1)\big)\xi_i .
\end{aligned}                                                  \tag{5}
$$
当 k 是奇数，最后的系数是正一。两秩相差一使这个系数不再含维数因子。另一方面
$$
    AA^\vee=((q+1)^2+q^2)\,\mathcal O_X-q(q+1)(L^t+L^{-t}),
    \qquad c(AA^\vee)=(1-t^2h^2)^{-q(q+1)} .
$$
因此这里的奇次消失是整系数恒等式，不依赖“自对偶只给两倍为零”的推断。由 (1) 与 (5) 得
$$
  c(W_i)\equiv (1-t^2h^2)^{-d(d+1)q(q+1)}
                     (1+(k-1)!\beta_i)
           \pmod {CH^{>k}(X)} .
$$
特别有 $c_2(W_i)=d(d+1)q(q+1)t^2 h^2$。这也给出了推广到任意奇数 k 所需的全部较低偶次项。偶数 k 时 (5) 中的系数改为 $-(2d+1)$，且背景在 k 次一般不消失，故不据此主张偶数次单件实现。

## 四　适用范围

以上输入必须是实际整循环。若输入只是一份有理霍奇类，第一节所需的提升仍待构造。[137](./137-hodge.md)详述这一边界。关于用稳定丛生成 Chow 环的已有研究，参见 [Mistretta 的工作](https://arxiv.org/abs/math/0310185)。这里记录限定秩、共同低次类和稳定张量的构造，不作优先权判断。
