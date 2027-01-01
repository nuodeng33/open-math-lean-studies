# 商格秩五的费马图，沿四维代数环面的三维纤维消去整个三次片

工作手证。沿 [189](./189-fermat-levels.md) 及平行稿 fermat-curves、fermat-surfaces。给一份满射
$$
               a:\mathbb Z^N\longrightarrow M\simeq\mathbb Z^5 ,
            \qquad a_i=a(e_i),\qquad h(a_i)=1 .
$$
$h$ 是整高度同态。取 $x\in A_d^N$ 各坐标非零、总和零，置 $\beta=a(x)$ 模格。要求
$$
               \sum_i\{y_i\}\ge3
                \quad\text{若各坐标非零且 }a(y)=\pm\beta\bmod M . \tag{1}
$$
这里量词遍历**整个实环面**的两份相应水平集。分裂高度写 $a_i=(v_i,1)$，$v_N=0$。记 $\Lambda=\ker h\simeq\mathbb Z^4$，由所有 $v_i$ 整生成。取 $P=\operatorname{conv}\{v_i\}$。按此分裂去掉 $\beta$ 的高度坐标，所得元素写成 $\lambda/d$，其中 $\lambda\in\Lambda/d\Lambda$。

令 $W$ 为 $P$ 正规扇的光滑射影细分，**保留原扇的每个光滑锥**，使用 [Cox–Little–Schenck 定理 11.1.9](https://pi.math.cornell.edu/~tsh/cornell-only/cox-little-schenck-toric.pdf#page=543)。记 $L$ 是 $dP$ 给出的生成线丛。有限群 $K=(\mu_d)^4$ 在环面上平移，作用在 $W$ 上并具有自然的 $L$ 线性化。

**工作定理。** 对 $W$ 中任一由下式给出的光滑超曲面 $S$，
$$
                 \sum_i c_i z^{d v_i}=0\qquad(\text{作为 }L\text{ 的截面}),
$$
均有
$$
                  H^3(S,\mathbb C)_{\lambda}
                    =H^3(S,\mathbb C)_{-\lambda}=0 .              \tag{2}
$$
若 (1) 对全部单位倍同时满足，整个有理轨道都消失。该定理不要求 $S$ 为 Calabi–Yau，允许某些列重复。一般 $c_i$ 的确给出光滑 $S$，因线性系含各顶点并无基点。以下用对数切丛直接计算。可比较 [Mavlyutov 对半丰沛三维簇的式 (11)、引理 5.1 及定理 5.2](https://arxiv.org/pdf/math/9812163#page=18)。

## 一　前两倍多胞体的内点禁阻

对 $k=1,2$ 均有
$$
              \operatorname{int}(kdP)\cap
                    (\pm\lambda+d\Lambda)=\varnothing .             \tag{3}
$$
若有一枚内点 $m$，则可取 $b_i>0$，
$$
             m/d=\sum b_i v_i,\qquad\sum b_i=k .
$$
确实先给所有位置各一份小的正数，再把余下部分按内点表示。全部这样的解在其仿射空间中含非空开集。若某位置在该空间上恒定，其坐标泛函消去 $\ker(a_{\mathbb R})$，故经 $M_{\mathbb R}$ 分解。因为 $a$ 是整满射，新泛函在 $M$ 上仍取整值。它在 $(m/d,k)$ 上的值模一因此等于 $\pm x_i$，不可能为整数。其余位置可同时微扰避开整数。于是 $b_i\bmod1$ 给一份全非零的实参数，其分数和至多 $k<3$，违背 (1)。

## 二　新增射线上的二维面也没有相关内点

设细分扇有射线 $\rho$，其在 $P$ 上取极小值的面为 $Q$。若 $\dim Q=2$，则
$$
           \operatorname{relint}(dQ)\cap(\pm\lambda+d\Lambda)
                                                    =\varnothing . \tag{4}
$$
此时 $\rho$ 在原扇相应二维锥的相对内部。$Q$ 恰在 $P$ 的两份刻面 $F_1,F_2$ 中。若有某枚 $v_i$ 不在其并中，那么 (4) 中假想的 $m$ 加上 $d v_i$ 就是 $2dP$ 中同角色的内点。因为唯一能在 $m$ 处取等的刻面不在 $dv_i$ 处取等。这与 (3) 矛盾。

否则所有 $v_i$ 都在 $F_1\cup F_2$。取 $v_0'$ 是 $Q$ 的一个顶点，在
$$
              \Lambda_Q=\Lambda/(\Lambda\cap
                                \operatorname{span}_{\mathbb R}(Q-Q))
$$
中看全部 $v_i-v_0'$ 的像。它们整生成这份秩二格，因 $v_N=0$ 且 $v_i$ 已整生成 $\Lambda$。所有非零像都落在两条射线上，分别是 $F_1,F_2$ 向该商格投影后的方向。这两条线方向的本原格向量于是构成整基，因为其整张成已含全部上述像。两射线张成的锥对偶于原扇的该二维锥，故后者为光滑锥。按细分的选择，不会在其内部添任何射线，与 $\rho$ 存在矛盾。这证明了 (4)。

## 三　等变消失

以下线丛用加法记。光滑射影环面簇上，若 $B$ 是全局生成的环面线丛，$H^j(-B)$ 仅在 $j$ 等于其多胞体维数时可能非零，权由多胞体相对内格点取负给出，见 [Cox–Little–Schenck 定理 9.2.7](https://pi.math.cornell.edu/~tsh/cornell-only/cox-little-schenck-toric.pdf#page=436)。因此 $H^j(W,K_W+kL)=0$ 对 $j>0,\ k\ge1$ 成立，且由 (3)，$H^0(W,K_W+kL)$ 对 $k=1,2$ 没有 $\pm\lambda$。又 $S$ 的所用截面为 $K$ 不变，故伴随及限制没有附加角色。由
$$
    0\to K_W\to K_W+L\to K_S\to0,\qquad
    0\to K_W+L\to K_W+2L\to K_S+L|_S\to0
$$
且 $H^1(W,K_W)=0$，得到
$$
             H^0(S,K_S)_{\pm\lambda}=
                         H^0(S,K_S+L|_S)_{\pm\lambda}=0 .         \tag{5}
$$

记 $D_\rho$ 为 $W$ 的全部不变素除子。对数切丛正合列给
$$
  0\longrightarrow\mathcal O_W^{\,4}
        \longrightarrow T_W
        \longrightarrow \bigoplus_\rho\mathcal O_{D_\rho}(D_\rho)
        \longrightarrow0 .
$$
在光滑环面坐标图上，第一箭头由各 $z_i\partial_{z_i}$ 生成，商正是各法丛之和，线性化为自然作用。张 $K_W$ 后给 $H^2(W,\Omega_W^3)=0$，因为 $H^2(W,K_W)=0$，$H^2(D_\rho,K_{D_\rho})=0$，均由光滑射影环面簇上结构层的高次消失及对偶得到。

张 $K_W+L$ 后给
$$
        H^1(W,\Omega_W^3(L))\simeq
             \bigoplus_\rho H^1(D_\rho,K_{D_\rho}+L|_{D_\rho}).
$$
右侧对偶是 $H^2(D_\rho,-L|_{D_\rho})$ 之和。限制线丛的权多胞体就是上一节的 $dQ$。具体取该面上的顶点 $dv_i$ 作标架，限制多胞体按 $-dv_i$ 平移到 $\rho^\perp$ 中，由各锥上的 Cartier 顶点即可检验。该平移不改变 $K$ 角色。由定理 9.2.7，只有二维面能贡献，故 (4) 消去全部 $\pm\lambda$ 项。

现在用
$$
 \begin{split}
    0&\to\Omega_W^3\to\Omega_W^3(L)\to T_W|_S\otimes K_S\to0,\\
    0&\to\Omega_S^2\to T_W|_S\otimes K_S\to K_S+L|_S\to0 .
 \end{split}
$$
第一列给 $H^1(S,T_W|_S\otimes K_S)_{\pm\lambda}=0$。第二列与 (5) 给 $H^1(S,\Omega_S^2)_{\pm\lambda}=0$。由 (5) 及复共轭即得 (2)。
