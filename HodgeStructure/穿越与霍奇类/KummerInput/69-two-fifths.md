# 四行双耦合的实际分次与符号

本组改用 [三秩 Kummer 显式模型](./kummer-three-eight.md) 的 $k=1$ 输入，及其中的两枚六秩 $G$ 和三秩 $V$，实际中心 $0<\delta\ll1$。本组处理四个实四元数行一起变换的真实输入。以下是几何手证。

## 1　反号线

沿用 [显式六线过滤](./kummer-seventy-two.md)，$M=jD_B,\ \Sigma=\sum E_a,\ \Delta=\Sigma/2,\ e=(4M-\Delta)/6$。一枚非平凡二挠特征 $\chi$ 给
$$
          Z=\tfrac14\sum\chi(a)E_a,\qquad
          L_\pm=-3e\pm Z=-2M+\tfrac12\sum_{\chi(a)=\pm1}E_a .
$$
两条均为实际整线。取一枚 $\chi(b)=-1$ 的二挠平移，作用于 $X$ 后交换两条线。它保持 $M$ 及 $G$ 至多差关于环面参数的二挠平坦线。确实在 [全扩张](./kummer-three-six.md) 的 $N_v$ 上，平移给出 Poincaré 线在 $b$ 点的值。$M$ 不变，球面扭的恒等扩张随之变化。额外参数线不动。两处参数 $x-y,x+y$ 的平坦差相乘为零。故两种号可选同一份 $V\boxtimes V$，$V$ 的两步过滤随之保留。

## 2　两份活动对在同一张曲面上

在一个位置 $(x,y)$ 取对应 $L_+$ 的 $\mathcal B_1$，分次为
$$
      G(x-y)L_+ V^\vee(x),\qquad G(x+y)^\vee V(y).
$$
在另一对 $(u,v)$ 取 $L_-$ 版的对偶 $\mathcal B_2^\vee$，允许两张图各自调整箭头方向。两个方向的非零一次类都存在。一边用 $V\boxtimes V$ 到实际直像的包含，另一边用其投影的对偶及相对 Serre 对偶。原光滑中心上各自同斜率，先不要求扩张稳定。更具体地，令 $B_+,B_-$ 为上述第一、第二行的丛。则
$$
 \operatorname{Ext}^1(B_-,B_+)=
 H^0(C^2,\mathcal Hom(V\boxtimes V,D)),\qquad
 \operatorname{Ext}^1(B_+,B_-)=
 H^0(C^2,\mathcal Hom(D,V\boxtimes V)).
$$
这里利用 K3 典范线平凡及两边处处一次集中，故相反方向的非零箭头确实同时可选。四行输入在本组始终为 $\mathcal B_1\otimes \mathcal B_2^\vee$，其曲面每秩一陈为 $Z$。

以 $W$ 为主册 588 的标量两行表，$X_i$ 为 590 的前八枚预列。这里将六枚曲面轴记为 $\Xi_i$，另记 $\Xi_7=(e-Z)/\sqrt2,\ \Xi_8=(e+Z)/\sqrt2$。在线性代数标记里用
$$
                  u=(z-w)/\sqrt2,\qquad v=(-z-w)/\sqrt2 .
$$
这只是标记，实际输入一律用整坐标 $x,y,u,v$。旧六预列和 $W$ 对此正交变换不变。最后两列变为 $(-X_8,-X_7)$。第二对的两枚曲面方向恰好交换，对偶又把最后两列的号翻回，故**两对的八列逐一同向**。

用 $\mathcal W=W(x,y)W(z,w)$，$C=\sum_{i=1}^8\epsilon_i X_i(x,y)X_i(z,w)$，$\mathcal X_i=X_i(x,y)W(z,w)+W(x,y)X_i(z,w)$。依主册 606 第三节，两对每秩去中心陈表分别形如
$$
      (1-3p_X/2) W
           -\sqrt2\sum_{i=1}^8\tfrac{\epsilon_i}2 \Xi_i X_i .
$$
校验时可直接用[主册外代数](../nine_input.py) 的 build 函数。即在一对 $(x,y)$ 上有
$$
 \begin{aligned}
 W&=1-6(p_x+p_y)+16p_xp_y-\sum_{i=1}^6\epsilon_i q_i(x)q_i(y),\\
 X_i&=q_i(x)(1-4p_y)+(1-4p_x)q_i(y)\quad(i\le6),\\
 X_7&=4(p_x-p_y),\qquad X_8=p(x+y)-p(x-y).
 \end{aligned}
$$
这里 $\epsilon_i$ 在前三枚为正，其余为负。两对相乘后，整张每秩去中心表为
$$
      (1-3p_X)\mathcal W
      -\sqrt2\sum_{i=1}^8\tfrac{\epsilon_i}2\Xi_i\mathcal X_i
      +p_X C .
$$

## 3　几个行矩阵

取
$$
      S_1=\operatorname{diag}(1,-1,1,-1),\quad
      S_2=(12)(34),\quad S_3:\ (x,y,z,w)\mapsto(w,-z,-y,x).
$$
设[42](./42-all-columns.md) 中 $M_a=S_a$。将四行一次字母一律除以 $\sqrt2$，用同一字母标记缩放后的各表。由[71](./71-nine-target.py) 对前两枚 $S_a$ 逐项核得
$$
 T_i(\mathcal W)=3\mathcal X_i,\quad
 Y_j(\mathcal W)=3\mathcal X_{6+j}\quad (i\le6,\ j\le2).
$$
$S_3$ 在此仅用于指定行变换和读出新列。
