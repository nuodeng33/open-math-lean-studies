# 曲面对应像上，一阶障碍为零已足以从曲面提起

工作手证。设 $k=\overline{\mathbb Q}$，$X$ 光滑连通复射影。记 $V_X^p$ 为主册 1331 的单列允许方向，$B^p(X)$ 与 $B^{p,p}(X)$ 如 [178](./178-surface-tangent.md)。令
$$
 \theta_X^p:H^p(X,\Omega^p_{X/\mathbb C})
       \longrightarrow H^{p+1}(X,\Omega^{p-1}_{X/\mathbb C})
                                         \otimes_\mathbb C \Omega^1_{\mathbb C/k}
$$
为绝对形式按底域微分个数过滤，保留第零和第一层时的连接。记 $L^a$ 为底域微分个数至少 $a$ 的部分。具体取
$$
 0\to \Omega^1_{\mathbb C/k}\otimes\Omega^{p-1}_{X/\mathbb C}
   \to\Omega^p_{X/k}/L^2\to\Omega^p_{X/\mathbb C}\to0 .
$$
全篇的普通 $(p,p)$ 空间与霍奇分解按标准比较识别，纯 Tate 移位的统一常数不影响子空间。

**工作定理。** 取有限份光滑射影曲面 $Y_i$ 和有理代数对应 $\Gamma_i\in CH^{p+1}(Y_i\times X)_{\mathbb Q}$，使得它们的像和为 $B^p(X)$。则
$$
        B^{p,p}(X)\cap V_X^p
           \ \subseteq\
        B^{p,p}(X)\cap\ker\theta_X^p
           \ \subseteq\
        \sum_i(\Gamma_i)_* V^1_{Y_i}.                                 \tag{1}
$$
反向包含用下一份的实际参数族得到。尤其第二箭头不用预知 $\Gamma_i$ 是否有代数的反向分裂，也不要求有代数数模型。

## 一　绝对连接就是在一份共同模型上的 Higgs 箭头

第一箭头由定义即得。取 $X$、各 $Y_i$、极化以及各 $\Gamma_i$ 中有限多个子簇的共同有限生成定义域 $K/k\subset\mathbb C$。铺展到函数域为 $K$ 的光滑整 $k$ 簇 $S$，缩小使所有簇族均为光滑射影，循环的每个分量对底平坦且相对余维正确。原来的域嵌入给出 $s\in S_{\mathbb C}(\mathbb C)$，其在 $S$ 中的像是泛点，所以取上述开部不会丢掉它。

对其中任一簇族 $\pi:\mathcal Z\to S$，记 $Z$ 为所指定的复纤维。对 $S$ 向的微分过滤也作相同两层截取，然后限制到 $Z$。其左端为
$$
       (\mathbb C\otimes_K\Omega^1_{K/k})\otimes\Omega^{a-1}_{Z/\mathbb C} .
$$
序列向上述绝对序列有自然映射，右端恒等，左端由
$\mathbb C\otimes_K\Omega^1_{K/k}\hookrightarrow\Omega^1_{\mathbb C/k}$
给出。这是单射，因特征零时可延长超越基。相干上同调与这里的系数张量相容，即使域微分维数无穷也可用有限仿射覆盖验证。基变到复数后，模型的左端恰由 $T_s^*S_{\mathbb C}$ 供给。

模型序列的一次连接经每个切向量取值，等于相应 Kodaira–Spencer 类的杯积再收缩，亦即该簇族上同调变分的 Higgs 箭头。可在小开片劈分相对微分，两片劈分之差为 Kodaira–Spencer 余圈，外幂只保留一项差便得到收缩公式。比较 [Katz–Oda 的 de Rham 构造](https://www.its.caltech.edu/~matilde/GaussManinKatzOda.pdf)及 [Griffiths 公式，讲义定理 12.13](https://people.maths.ox.ac.uk/horawa/math_731_Hodge.pdf#page=111)。因此 $\theta_Z^a$ 为零恰当模型上这个 Higgs 箭头为零。这里只在指定向量上判断消失；向量本身不必在 $K$ 上定义。

## 二　把障碍放到可单射的那一份补空间

在同一个 $S_{\mathbb C}$ 上，所有对应共同给出极化有理霍奇结构变分间的一枚态射
$$
         P:\bigoplus_i R^2(\pi_{Y_i})_*\mathbb Q(1)
                                    \longrightarrow R^{2p}(\pi_X)_*\mathbb Q(p).
$$
确实每份铺展循环的类限制到纤维给出水平类，杯积和沿光滑射影纤维积分保持水平，且逐纤维按所列扭转保持霍奇型。这里不要求在某个开部它的像已穷尽每个纤维上的全部曲面对应。

源的核 $\mathbb K=\ker P$ 是子局部系统且逐点为霍奇子结构。用源变分的极化取 $\mathbb L=\mathbb K^\perp$。必要时在源上按原始分解对各项选取标准极化，不能不加区分地把整个二次上同调上的交叉型称为极化。极化在每个霍奇子结构上非退化，故
$$
           \mathbb K\oplus\mathbb L=\bigoplus_i R^2(\pi_{Y_i})_*\mathbb Q(1).
$$
两边投影均水平且逐点保滤过，故为变分间的态射。具体而言，作用于每个滤过子丛的幂等投影给出全纯直和分解，各分量的 Higgs 箭头仍保持这份拆分。$P$ 在 $\mathbb L$ 上单射，逐霍奇型也单射。

取 $b\in B^{p,p}(X)\cap\ker\theta_X^p$。在 $s$ 处选 $\mathbb L_s$ 中唯一映到 $b$ 的复向量 $u=(u_i)$，各 $u_i$ 的未扭转型为 $(1,1)$。第一节使 $b$ 在模型上的 Higgs 像为零。故 $u$ 的 Higgs 像也为零，因为它落在 $\mathbb L_s$ 的相应分次中，而 $P$ 在该分次单。于是每个 $\theta^1_{Y_i}(u_i)=0$。一次形式没有第二层底域过滤，连接正合性直接给 $u_i\in V^1_{Y_i}$。这证明了 (1)。

本证明不把 $\ker\theta_X^p$ 直接认作 $V_X^p$，也未从全部有理霍奇向量出发构造所需的曲面对应。它只在已经来自曲面的有理子结构内，强制每个允许方向都能由允许的曲面方向取得。
