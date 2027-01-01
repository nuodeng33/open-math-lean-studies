# 两条反向正合列的粘合导数

沿 149，$Y=X\times U$，$D$ 为两张参数 $\mathbf P^1_s$ 在 $s=0,1$ 两处粘合。给 $Y$ 上一份实际丛 $\mathcal M$ 和两枚自同态 $F_+,F_-$，形成两条短正合列
$$
  0\to K_\pm\to\mathcal M\xrightarrow{F_\pm}K_\mp\to0,\qquad
                          K_\pm=\ker F_\pm .                        \tag{1}
$$
所有项为丛，映射 $F_\pm$ 的像按在 $\mathcal M$ 中的实际子丛识别。假定在 $\lambda=0$ 两箭头相同，记作 $d$，于是 $d^2=0$ 且 $\ker d=\operatorname{im}d$。再置
$$
                 M=\mathcal M|_0,\qquad
                 N=\left.\frac{F_+-F_-}{2\lambda}\right|_0 .
$$
写 $Z=(F_++F_-)/2$。由两次零复合，$Z^2=0\bmod\lambda^2$ 且 $N$ 与 $d$ 交换。将 $M$ 看成 $X[z]/z^2$ 上由 $z=d$ 定义的丛 $R$。局部提起链首给出自由基。

**工作命题，手证待独审。** 这时
$$
                   [z]\,C_p(R,N)\in A^p_\mathbb C(X).                \tag{2}
$$
不要求 $N$ 本身幂零。关键假设是两条正合列在同一张**真实开曲线**上存在，仅在一阶存在不足以应用 149。

## 一　造出两节点曲线上的丛

对正负两条正合列，各取相应 $\mathbf P^1_s$ 上的拉回。按 $K_\pm\to K_\pm\otimes\mathcal O(1)$ 作推出，箭头乘在 $s=0$ 消失的标准截面。所得 $\mathcal F_\pm$ 是 $K_\mp$ 以 $K_\pm\otimes\mathcal O(1)$ 为核的扩张。在 $s=1$ 以截面值作标架，扩张是原 $\mathcal M$。在 $s=0$ 预选两张片相同的线丛标架，推出沿零映射，得到有指定分裂的 $K_\pm\oplus K_\mp$。

将 $s=1$ 两份按 $\mathcal M$ 的恒等粘合，$s=0$ 按交换粘合，得到 $Y\times D$ 上实际丛 $\mathcal F$。在任一节点，取分量上两组框架并把各自节点值调成规定的同一组，匹配截面正是局部自由模，故粘合确实是丛。

## 二　只计算 $\lambda$ 的一次项时的共同光滑分裂

以下对 $X$ 作 Dolbeault 消解，$s$ 方向只用结构层，$\lambda$ 只保留至一次。这计算代数层上同调，由适当 GAGA 或在 $X$ 与射影曲线分别做解析比较即可。令 $V=R/zR$。固定光滑双数标架，即取光滑分裂识别
$$
  M=V\oplus V,\qquad
  d=\begin{pmatrix}0&I\\0&0\end{pmatrix},\quad
  N=\begin{pmatrix}n&T\\0&n\end{pmatrix},\quad
  \bar\partial_M=\begin{pmatrix}\bar\partial_V&\beta\\0&\bar\partial_V\end{pmatrix}.
$$
两份 $V$ 的顺序是 $zV,V$，故 $R$ 上的算子和全纯结构写成 $n+zT$ 与 $\bar\partial_V+z\beta$。

在模 $\lambda^2$ 时可延拓上述光滑识别，使 $Z$ 始终就是 $d$。具体先把第二份 $V$ 的光滑包含提升，再用 $Z$ 作用作为第一份的包含。因 $Z^2=0$ 及约化后为基，得到所求光滑识别。故在同一份 $M[\lambda]/\lambda^2$ 上
$$
                           F_\pm=d\pm\lambda N .
$$
这里无需让 $\mathcal M$ 的全纯结构为常量。

在这份坐标下，模 $\lambda^2$ 有
$$
   K_\pm=\{(a,\mp\lambda n a)\},\qquad
           F_\pm(a,b)\text{ 在 }K_\mp\text{ 的首坐标为 }
                             b\pm\lambda(na+Tb).
$$
于是对 (1) 取下列光滑的适配分裂 $H_\pm:K_\pm\oplus K_\mp\to\mathcal M$，各核用首坐标表示，
$$
         H_\pm=\begin{pmatrix}I&0\\ \mp\lambda n&I\mp\lambda T\end{pmatrix}.
$$
它们确实在第一项给核包含，在第二项给 $F_\pm$ 的截面。推出丛在 $s=1$ 的粘合矩阵（从正到负）为
$$
                  H_-^{-1} H_+
                    =I-2\lambda\begin{pmatrix}0&0\\n&T\end{pmatrix}.
                                                                    \tag{3}
$$
在 $s=0$ 则始终为同一个交换矩阵，导数为零。

## 三　正规化图中没有遗漏分量内部的导数

在 $\mathcal F|_{\lambda=0}$ 上，沿 $X$ 的 Atiyah 类记作 $A$，一次变形类记作 $\kappa$。过渡矩阵微分给 $\mathcal F$ 的 $d\lambda$ 项恰为 $\kappa\,d\lambda$，故限参数后只需计算
$$
             \operatorname{Tr}(\kappa A^p)/p!
$$
的 $H^1(\mathcal O_D)$ 系数，整体符号按 $v,d\lambda$ 的顺序固定。因为 Atiyah 类的两种次数均为一，取迹后 $d\lambda$ 的各个位置贡献相同。

具体用正规化两项复形，左端为两张分量，右端为两个节点，联同 $X$ 上的 Dolbeault 复形取总化。可在推出丛上取第 2 节的光滑分裂，故分量上是 $K_\pm\otimes\mathcal O(1)$ 与 $K_\mp$ 的光滑直和，全纯结构为上三角，非对角扩张项按所选截面乘 $s$。取 $V$ 上一份 $(1,0)$ 联络 $\nabla$，在 $\lambda=0$ 以两对角相同的方式作用于二者。它沿 $X$ 微分，在 $s=0$ 与交换相容，在 $s=1$ 与恒等相容。故 $A$ 可用一份沿两张分量**在节点严格相合**的矩阵值余圈表示。在 $s=1$ 其值为
$$
                 A_1=\begin{pmatrix}F&J\\0&F\end{pmatrix},
             \qquad F=[\nabla,\bar\partial_V],\quad
                    J=[\nabla,\beta].
$$
这就是对角联络与各片全纯结构的交换子。所用整体 Atiyah 常数在两边同取。

$\kappa$ 的代表是各片全纯结构的一次变化及两个节点的粘合导数。可从短正合列 $0\to\mathcal F_0\to\mathcal F\bmod\lambda^2\to\mathcal F_0\to0$ 中取局部光滑截面直接计算。各片的变化是上三角矩阵，只有对角两项能与 $A^p$ 的分量部分取迹。两份对角变化是 $K_+$、$K_-$ 的全纯结构变化，交换次序但取迹后相加相同，且与 $s$ 无关。因此两分量的结果是同一份从 $X$ 拉回的闭形式，在所取 $H^1(\mathcal O_D)$ 里没有贡献。等价地，可在正规化复形里减去此对角拉回。

因为 $A$ 本身在节点严格相合，右乘 $A^p$ 对正规化两项复形按分量和在节点分别乘即可，由差映射的乘法相容性验证，无需为两个任意余圈选择对称乘法。$s=0$ 的节点项为零。因此 $s=1$ 的节点项单独给出全部所求系数，它取迹后确为闭形式，因为两份分量内部的迹之差已为零。

## 四　读出原迹

由 (3)，取节点差的统一方向后得
$$
 \begin{aligned}
       p!\,\rho_p(\mathcal F)
       &=\pm2\operatorname{Tr}\left(\begin{pmatrix}0&0\\n&T\end{pmatrix}
                                       A_1^p\right)\\
       &=\pm2\left(\operatorname{Tr}(T F^p)+
               \sum_{i+j=p-1}\operatorname{Tr}(nF^i J F^j)\right)\\
       &=\pm2 p!\,[z] C_p(R,N).
 \end{aligned}
$$
最后一式因为 $R$ 的 Atiyah 代表是 $F+zJ$，其上算子为 $n+zT$。由 149，左边为复代数方向，故 (2) 成立。若只计算矩阵 $T$ 的对角贡献，会漏掉 $n$ 与底上一阶丛变形的全部共同作用。
