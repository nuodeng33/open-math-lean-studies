# 双平面与分歧六次曲线恰好共享哪一层整单值

这组手证的目标是求出两个群的**实际联合像**。令 $\mathcal U$ 为光滑三元六次式的系数开集，保留非零标量。令 $S$ 为双平面，$\pi:S\to P=\mathbb P^2$ 为覆盖，$R\subset P$ 为分歧六次曲线。令 $h$ 是直线类的拉回，
$$
 V=h^\perp\subset H^2(S,\mathbb Z),\quad Q(x)=(x,x)/2,\quad
 V\simeq \mathbb U^2\perp E_8(-1)^2\perp\mathbb Z g,\quad Q(g)=-1 .
$$
记 $\Gamma=O^+(V)$，上标表示保留定向正二平面域的一个分支。记 $\mathcal M=\operatorname{Mod}(R)[\phi_3]$，其中 $\phi_3$ 为 $\mathcal O_R(1)$ 给的三旋结构。沿用[第七十份](./70-kernel-loop.md)的 $r,s$。将证明
$$
  \boxed{(r,s)(\pi_1(\mathcal U))=\mathcal M
                 \mathop{\times}_{\operatorname{Sp}_{20}(\mathbb F_2)}\Gamma .} \tag{1}
$$
本份给两侧的满射和共同商。第七十六、七十七份证明 $s(\ker r)=\Gamma[2]$，这就足以给 (1)。所用映射类群无标点。

## 一　曲线模二群从带分歧覆盖自然出现

以下同调均用 $\mathbb F_2$。有一条自然的短正合列
$$           0\to\mathbb F_{2,P}\to \pi_*\mathbb F_{2,S}
                        \to j_!\mathbb F_{2,P\setminus R}\to0 ,
$$
其中 $j:P\setminus R\hookrightarrow P$。末箭头在覆盖开部将两点上的值相加，在分歧处为零。局部常值截面在分歧点的连通小逆像上取同一值，故相加的截面确在该点附近为零。逐茎可验正合。由有限映射的高阶直像消失，$H^1(P,R)=H^3(P)=0$ 给
$$              H^2(S)/\langle\bar h\rangle \simeq H^2(P,R).             \tag{2}
$$
又有
$$              0\to H^1(R)\to H^2(P,R)\to H^2(P)\to0,
$$
因为直线类限制到六次曲线的次数为偶。右边的合成 $H^2(S)\to H^2(P)$ 的核正是 $\bar h^\perp$。事实上 $\pi_*$ 的上述相加映射再接 $j_!\to\mathbb F_{2,P}$ 是底空间系数上的模映射，故与乘直线类相容。它在顶次上为同构，因为 $H^4(P)\to H^4(S)$ 为二倍即零，$H^5(P)=0$，且 $H^4(P,R)\to H^4(P)$ 为同构。

积分配对 $x\mapsto(x,h)$ 满射，故 $V/2V=\bar h^\perp$，该空间的极根基为 $\langle\bar h\rangle=\langle\bar g\rangle$。得到无需挑选 theta 特征的单值等变同构
$$              W=(V/2V)/\langle\bar g\rangle \simeq H^1(R,\mathbb F_2).
                                                                        \tag{3}
$$
这里每一步对分歧对的局部平凡化自然，特别对沿参数闭路的同胚自然。一枚整等距若在 $W$ 上平凡，在 $V/2V$ 上只能使每个向量加上一枚根基倍数。二次式 $Q\bmod 2$ 在非零根基上为一，故该倍数总为零。于是 $\Gamma$ 在 $W$ 上作用的核恰为通常的二级主同余群
$$                 \Gamma[2]=\{A\in\Gamma\mid (A-I)V\subset2V\}.        \tag{4}
$$

## 二　两份单值各自的准确像

由 [Banerjee–Salter 定理 A](https://nsalter.science.nd.edu/research/CImonodromy.pdf#page=1)，曲线侧的像为 $\mathcal M$。从射影方程提升到系数开集的纤维 $\mathbb C^\times$ 连通，故不缩小此像。三旋绕数在 Dehn 扭转下按交数线性改变，所以每枚非分离圈的三次扭转均保留 $\phi_3$。它模二仍为同一枚辛变换。每一条非零模二向量都能由这样的圈代表，因为可将其提升为本原整向量。故在 $H^1(R,\mathbb F_2)$ 的像为整个辛群。式 (3) 将两份辛型相互识别。确实两者均非退化，且任一对全部辛变换不变的双线性型与原型相差一个标量，因为与全部秩一辛变换交换的线性算子保持每条直线。二元域的非零标量只有一。

K3 侧有 $s(\pi_1(\mathcal U))=\Gamma$。详述由周期域到这里的提升，特别补上在二次极化情形不能省掉的中央元。由[极化 K3 周期描述，Gritsenko–Hulek–Sankaran 定理 2.9](https://arxiv.org/pdf/1012.4155#page=12)，在一个周期域分支上删去与极化垂直的根超平面。固定极化的整格作用是保留分支且在判别群上平凡的群。这里 $|V^\vee/V|=2$，故为全 $\Gamma$。再限制到极化线性系给出光滑六次双平面的开部，并删去除 $\pm I$ 外的稳定子位点。据 [Yu–Zheng 第 2 节定理 2.1 对 Shah 与 Looijenga 结果的叙述](https://arxiv.org/pdf/1809.06589#page=5)，光滑平面六次曲线的模空间对应代数开嵌入，逆像恰为周期域删去可除度一和二的两种根超平面配置。第二项可行，因为除 $\pm I$ 外没有在整个周期域上平凡的等距，且作用正常不连续。所得逆像连通，删去的是真解析子集。于是可把一份标记周期和它被任意 $A\in\Gamma$ 变换后的标记周期用一路径联结。

沿该路由局部 Torelli 取局部标记极化族。极化的完整线性系、其射影标架及分歧方程的非零标量均可局部选取。邻路段按相同标记周期由强 Torelli 识别，忘记标记时在原始格上至多差中央正负号。端点的平面模型射影同构，因 $\operatorname{PGL}_3(\mathbb C)$ 与非零标量群连通，可在同一同构类中接回系数起点。由此实现 $A$ 或 $-A$。标量正转一周在 $R$ 上恒等，在 $S$ 上是换层，对 $V$ 是 $-I$，因为换层的有理不变群在二次上恰来自平面。故两个选择都可实现。

由 (3)–(4) 已得联合像包含于 (1) 右侧，且
$$                    -I\in s(\ker r)\subseteq\Gamma[2].
$$
反包含需要把第七十份的颈部闭路从秩二计算加强到整格生成。单靠连通 Zariski 闭包不够。
