# 高次截面的有理周期逼近 I　精确幂指数与全部坐标同时饱和

**工作手证及审查。** 沿用 W1169、W1178、W1180 和整提升 27–29。令 $X$ 光滑连通复射影，$M=2n\ge4$，充分高次完整线性系光滑底为 $S^0$。写
$$
    0\longrightarrow V_{\mathbb Z}\longrightarrow E_{0,\mathbb Z}
          \longrightarrow P_{\mathbb Z}\longrightarrow0,\quad
 E_{0,\mathbb Z}=H^M(X,Y;\mathbb Z),\quad
 P_{\mathbb Z}=\ker(H^M(X,\mathbb Z)\to H^M(Y,\mathbb Z)).
$$
$V_{\mathbb Z}$ 是 $H^{M-1}(Y,\mathbb Z)$ 模环境像，是自由群，$P_{\mathbb Z}$ 可带挠。$P_{\mathbb Z}$ 在光滑底不变，因为限制映射来自常系数环境类。$v=\operatorname{rank} V_{\mathbb Z}>0$。用整提升与 $F^n$ 提升之差取得本原整霍奇群到
$$
             V_{\mathbb C}/(F^n V_{\mathbb C}+V_{\mathbb Z})
                             =V_{\mathbb R}/V_{\mathbb Z}
$$
的相对读数 $\nu$。无需 $H^{M-1}(X,\mathbb C)=0$，此处有意对环境部分取商。基底上以局部平坦整基识别实环面，固定最大范数。改变局部基或改用任一固定光滑度量都不改变逐点的幂指数。

## 一　列独立性足以给出强极端性

取 $w\ge1$ 枚整本原霍奇向量 $\lambda_1,\ldots,\lambda_w$，其有理化线性独立。在一份单连通坐标开部，给 $\nu(\lambda_j)$ 取实 Betti 提升为 $v\times w$ 矩阵 $F$。它实解析。具体地，取平坦整提升 $u_j$，在 $F^n$ 中局部全纯提升 $\lambda_j$。两者相减模 $F^nV_{\mathbb C}$ 后，沿 $V_{\mathbb R}\xrightarrow{\sim}V_{\mathbb C}/F^nV_{\mathbb C}$ 的逆得到唯一实向量。改变整提升只改变一份局部常整列。在万能盖上这个构造可单值延拓，不要求全局有全纯分裂。

任一非空实开球上的 $F$ 像都在整个矩阵空间中 Zariski 稠密。若实多项式在球上复合为零，则在整个连通万能盖为零。沿对 $V$ 为恒等的闭路延拓，$F$ 改变一个常整矩阵，其列为 $\pm\tau_\gamma(\lambda_j)$，符号一致。W1169 的位移张成全部 $\operatorname{Hom}(P_{\mathbb Q},V_{\mathbb Q})$。由输入的有理独立性，限制后张满全部矩阵。位移群对加法闭，故实际含有某个统一正整数倍的全整矩阵格。把球中任一点沿该格平移，一个在这整个陪集上为零的多项式只能恒零。

常数一及每一份不同的非空子式，在矩阵多项式环中线性独立。每个子式的一项已唯一决定它的行集与列集。故其复合在每一开球上实线性独立。于是 [Beresnevich、Kleinbock、Margulis 第 2.2 定理及第 2.4 推论证明](https://arxiv.org/pdf/1302.6560#page=5) 的强非平面性及解析好性均满足。实参数块使用 Lebesgue 测度，为 Federer 测度。对可数多份局部图、整输入表及固定的有理可逆行列变换同时取满测度交集。这里结论是**测度几乎处处**，没有得到按可数个真代数闭集定义的很一般结论。几何上需避开的可数多个真代数闭集可再一并删去。

## 二　Dirichlet 近似的所有坐标都被占用

在上述满测度集合中，任意 $\epsilon>0$ 均有 $c_\epsilon>0$，使对每个非零 $q\in\mathbb Z^w$ 及其最近整向量 $p\in\mathbb Z^v$，
$$
            \prod_{j=1}^v |(Fq-p)_j|
              \ge c_\epsilon \left(\prod_{i=1}^w \max(1,|q_i|)\right)^{-1-\epsilon}.
                                                               \tag{1}
$$
按上述论文式 (1.2)，强极端性只允许有限多个例外。若某一非零输入恰令其中一行等于整数，其任意正倍都例外，故不会发生。于是可将有限例外吸入正的常数。

令 $T\to\infty$。Dirichlet 抽屉法给非零 $q$，$\|q\|_\infty\le T$，使
$$
                            \|Fq-p\|_\infty\ll T^{-w/v}.
$$
事实上任何满足右侧 $T^{-w/v+o(1)}$ 的非零输入序列都同时满足
$$
              |q_i|=T^{1+o(1)}\quad(1\le i\le w),\qquad
              |(Fq-p)_j|=T^{-w/v+o(1)}\quad(1\le j\le v).
$$
对第一个结论用 (1) 与上界，$q$ 坐标乘积至少为 $T^{w-o(1)}$，各坐标至多 $T$。第二个结论用 (1) 取得误差乘积的下界，再用各个误差上界。$o(1)$ 的取法是先固定任意正 $\epsilon$ 再取极限，随后让 $\epsilon$ 变小。

更强的是，每个固定非零有理线性形式 $\ell$ 都有
$$
         |\ell(q)|=T^{1+o(1)}\qquad\text{或}\qquad
         |\ell(Fq-p)|=T^{-w/v+o(1)}
$$
分别按定义域为输入或输出解读。对输入，将该形式清分母并除公因子，补成整幺模矩阵 $C$ 的首行，对 $FC^{-1}$ 和 $Cq$ 应用同一论证。对输出同理作幺模左乘，变换后的误差趋于零，故整数目标仍为最近向量。所有固定形式同时成立，不声称对随 $T$ 改变的形式一致。

## 三　允许分母时的精确指数

令 $A$ 为原簇整代数循环中属于 $P_{\mathbb Z}$ 的群，选自由商的一组整代表 $a_i$，秩 $r$。若整本原霍奇类 $\lambda$ 不属于 $A\otimes\mathbb Q$，对 $w=r+1$ 取列 $\nu(\lambda),-\nu(a_1),\ldots,-\nu(a_r)$。上面的 Dirichlet 输入有第一坐标 $|m|=T^{1+o(1)}$，可全体换号使 $m>0$。又 (1) 给出每份输入的原误差至少为 $T^{-w/v-o(1)}$。从而
$$
 \boxed{\quad
 \min_{\substack{1\le m\le T,\ q\in\mathbb Z^r\\ |q_i|\le T}}
       \frac{\operatorname{dist}(m\nu(\lambda)-\sum_i q_i\nu(a_i),0)}{m}
                      =T^{-1-(r+1)/v+o(1)} .\quad}                     \tag{2}
$$
这里距离是到整格的实环面距离，先取模整的距离，再除以 $m$。切勿直接对环面点除以 $m$ 而未说明全部分支。若 $\lambda$ 有理代数，则固定某个正整数倍已是这些代表的整组合，必要时再消掉有限挠群。故最终值恒零。$r=0$ 的情形仍成立。

同一证明允许各输入上限为 $T^{u_i}$，$u_i>0$。取列下标 $0,\ldots,r$，第一列的上限对应 $m$，则指数变成
$$
                         -u_0-\frac{\sum_{i=0}^r u_i}{v}.
$$
抽屉中使用各边长 $\lfloor T^{u_i}\rfloor$ 的整点盒，(1) 迫使每一输入达到各自的 $T^{u_i+o(1)}$。进一步若各输出容许误差为 $T^{-b_j}$，$\sum b_j=\sum u_i$，$b_j>0$，用不等边的环面盒划分后，各行同样达到 $T^{-b_j+o(1)}$。
