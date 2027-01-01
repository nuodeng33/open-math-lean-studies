# 417　一般两分量半稳定退化的中次同调测试

取光滑复代数曲线上的射影族，中央附近总空间光滑，仅中央纤维
$$
                      X_0=A\cup_D B
$$
可以奇异。$A,B$ 光滑射影，复维 $d\ge2$ 为偶数，横截沿光滑除子 $D$ 相交，各重数一。允许 $D$ 不连通。记附近纤维为 $F$，以下同调均取有理。先不假定任何标准猜想。

## 一　中间三种测试各需几份

记 $P=H_d(A)\oplus H_d(B)$，$i_A,i_B$ 为两份嵌入，$X_A=A,X_B=B$。令
$$
 \begin{split}
 g_i &: H_d(X_i)\longrightarrow H_{d-2}(D)\quad\text{为与 }D\text{ 相交},\\
 e &: H_d(D)\longrightarrow P,\qquad e(u)=(i_{A*}u,-i_{B*}u),\\
 I&=\operatorname{im}e,\qquad
 K=I^\perp/I=\{(x,y):g_A x=g_B y\}/I,\\
 V&=\ker\!\big(H_{d-1}(D)\longrightarrow H_{d-1}(A)\oplus H_{d-1}(B)\big).
 \end{split}
$$
两法丛相互对偶，因此 $I$ 全迷向。正交以 $P$ 上两交型之和计算。记
$$
                   a=\dim I,\quad k=\dim K,\quad v=\dim V.
$$
则
$$
                  \dim H_d(F)=k+2v,\qquad k=\dim P-2a.                \tag{1}
$$
这里只用 Steenbrink 权谱序列的两分量形式，见 [Dan–Kaur，命题 2.3](https://arxiv.org/pdf/1908.02279#page=5)。在上同调总次 $d$，中间格为限制差的核除以 Gysin 差的像，左右各为一次余核与对偶核。经 Poincaré 对偶即上表，第二页退化。无需原纤维上有一份代数的谱序列分裂。

## 二　穿越带在缝上的投影恰可取遍 $V$

小管模型是两法线中的 $rs=\epsilon$，$\epsilon>0$。用中央两 Cartier 方程线丛的单位圆丛 $L\to D$，两侧按乘积标架相认，圆方向相反。取尺度 $\delta$，则附近纤维由 $A^\circ,B^\circ$ 及 $L\times[\epsilon/\delta,\delta]$ 拼成，其中 $X_i^\circ$ 是删去小开管的紧流形。可用到 $D$ 的光滑管投影和两方程线丛到其中央限制的光滑同构，使两方程乘积为参数。沿 $D$ 由逆函数定理即得此模型。管外由有边界光滑平凡化延续。局部标架可取半代数，见下页。

对这个拼接取 Mayer–Vietoris。我们核对
$$
 Z=\ker\big(H_{d-1}(L)\longrightarrow H_{d-1}(A^\circ)\oplus H_{d-1}(B^\circ)\big)
            \longrightarrow V                                                \tag{2}
$$
由投影给出满射。这一步有必要，因为任意 $D$ 上的代表都未必有平凡的法线，沿一份标架封口也未必够。

写 $c:H_d(D)\to H_{d-2}(D)$ 为第一法丛的 Euler 类作用，$h=\operatorname{rank} c$，$r_i=\operatorname{rank}g_i$，$b=\dim P$。由圆丛 Gysin 序列，(2) 核恰为
$$
                  (\operatorname{im}g_A\cap\operatorname{im}g_B)/\operatorname{im}c .
$$
确实投影为零的类来自 $H_{d-2}(D)$ 的整圆转移，其在各 $H_{d-1}(X_i^\circ)$ 中的核正为 $g_i$ 的像，由相对管的 Thom 序列。又 $g_A-g_B$ 的秩为 $a$。故
$$
                        \dim Z\le v+r_A+r_B-a-h .                              \tag{3}
$$

在前一项
$$
 C=\operatorname{coker}\big(H_d(L)\longrightarrow H_d(A^\circ)\oplus H_d(B^\circ)\big)
$$
投到 $\ker g_A\oplus\ker g_B$ 后还须商去 $e(\ker c)$，维数 $a-h$，因为 $H_d(L)$ 投影恰为 $\ker c$ 且 $\ker e\subset\ker c$。余下圆转移的贡献至多 $v$。具体说，各侧从 $H_{d-1}(D)$ 转移到 $H_d(X_i^\circ)$ 的核为 $H_{d+1}(X_i)$ 与 $D$ 的相交像。两侧转移还要模掉来自 $H_d(L)$ 的共同转移，故所得至多是 $H_{d-1}(D)$ 除以两个核之和，后者的余维正是 $v$，用交型对偶即可。因而
$$
                        \dim C\le b-r_A-r_B-a+h+v .                             \tag{4}
$$
由 Mayer–Vietoris，$\dim H_d(F)=\dim C+\dim Z$。式 (3)、(4) 的上界之和正是 (1)，故两个上界都取等。特别 (2) 满射。这个证明不要求任一单侧限制映射满。

## 三　选成具体链

对 $K$ 的任一基在 $I^\perp$ 取提升。每个 $(x,y)$ 用两侧与 $D$ 横截的有理实 $d$ 维链表示，使交链分别为 $\sigma_A,\sigma_B$，实维 $d-2$。横截可逐个光滑单形连同各面同时作，或对整张链作一般小微分同胚。把链在 $D$ 附近拉直到交链的法圆盘。可用实定向吹起后的领圈坐标，把靠边一段替为投影及其整圆乘半径，再以过渡领圈接回，因横截使边界映到 $L$ 为交链上的整单位圆。各面作相同改变，边界仍抵消。

因 $g_A x=g_B y$，可取 $D$ 上实 $(d-1)$ 链 $\sigma$ 补两交链之差。将外侧两条横截链各自沿整圆乘半径接到同一中间半径 $\epsilon^\tau$，再在该处添上 $\sigma$ 的整圆转移。两侧圆方向相反，配适当号后得闭 $d$ 链 $C(x,y)$。下文 $\tau\in(0,1)$ 是固定有理数，避开所有消失圈的指数。

对 $\gamma\in V$ 的基按 (2) 取 $L$ 上实 $(d-1)$ 闭链 $z_\gamma$，投影为 $\gamma$，两端在 $X_i^\circ$ 各有封口。用
$$
                     z_\gamma\times[\epsilon/\delta,\delta]
$$
加两封口得到 $d$ 链 $J(\gamma)$。最后对 $H_{d-1}(D)$ 中与 $V$ 完美配对的任一 $v$ 维子空间 $V'$ 的基，在各个相异半径 $\epsilon^{\beta_j}$ 上取整圆转移 $T(\gamma'_j)$，$0<\beta_1<\cdots<\beta_v<1$ 有理。其类不依赖半径。

这三表是 $H_d(F)$ 的基。先用到中央纤维的收缩把 $J$ 经中央 Mayer–Vietoris 边界读成 $\gamma$，$C,T$ 的边界皆为零。$C$ 的收缩在 $P/I\subset H_d(X_0)$ 为给定的 $(x,y)$，因为中间桥投至维数至多 $d-1$ 的链，$T$ 的收缩为零。这也可直接将中间一段圆管压到 $D$，其余两段半径重参数化回两法圆盘。最后用 $J(\gamma)$ 测 $T(\gamma')$，交数在统一号下就是 $\gamma,\gamma'$ 在 $D$ 的交数。理由是半径横截一次，圆丛中整圆转移与 $z_\gamma$ 的交数由投影公式计算。由 (1) 此三表已满。
