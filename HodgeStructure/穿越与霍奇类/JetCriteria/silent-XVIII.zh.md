# 一条单支参数用整 K₀ 代替全体高次 K 群

**工作手证，待独审。** 沿用 [XVII](./silent-XVII.zh.md) 的 $k,X,P_X,I_{a,b}^w,C,\chi$。设 $0\le w\le 2b$，置
$$
                   h=2b-w,\qquad \ell=b-a+1.
$$
选定一张椭圆曲线 $E/k$ 和 $u\in H^1(E,\mathcal O_E)$ 的非零基向量。令 $L=E^h$，$u_h=u^{\boxtimes h}$，$h=0$ 时用 $\operatorname{Spec} k,1$。取
$$
       \mathcal K=\ker\big[K_0(X\times_k L\times_k C)
                  \longrightarrow K_0(X\times_k L\times_k\mathbf P^1)\big].
$$

**单参数结论。** 由这一个整群就能取得完整的 $I_{a,b}^w$。固定 $a,b,w$ 时，参数与投影均可在 $k$ 上预选，与输入 $X$ 无关。这里不要求一个整类由单个丛表示，整类可以是两丛之差。

## 一　如何无歧义地读出

在 $Z=X\times_k L$ 上用 XVII 的 $w'=2b$ 版本，得
$$
           \mathcal K\longrightarrow H^{2b}_{\rm dR}(Z/\mathbb C)/F^{b+1}
                        \quad\text{像为 } I^{2b}_{a,b}(Z).
$$
再投到 $L$ 的形式零次，取上同调次数 $w,h$，在 $L$ 上用 $u_h$ 的对偶收缩。所得为 $H^w_{\rm dR}(X/\mathbb C)/F^{b+1}$ 中的向量。参数的半正规化是 $\mathbf P^1\times L$。按 XVII 第二节，$K_1$ 的限制已经整满，所以**整个相对负循环零次类**均与任何平凡化无关。先用 $\mathbb C$ 底的相对负循环、再经普通循环投影，与先用绝对版本、在末步才转到 $\mathbb C$ 底给出同一映射。这里的独立性覆盖全部高阶，不只覆盖形式一次的投影。主册 W1382 另处理更一般参数的一阶独立性，此处不依赖那一结论。

## 二　像没有变化

记 $P_L=R\Gamma(L,\Omega^\bullet_{L/k})$。在 $k$ 底上，$P_Z$ 为 $P_X\otimes_kP_L$，使用累加滤过，至少每个有限截断都按 XVII 第三节成立。于是有
$$
      F^aP_Z/F^{b+1}\longrightarrow
             (F^aP_X/F^{b+1})\otimes(P_L/F^1).
$$
对相应总次数取 Künneth 分量及 $u_h^\vee$，给必要方向。因为这些映射与换到 $\mathbb C$ 底相容，所得恰有 $X$ 上绝对段 $[a,b]$ 的一份原像。

反过来，取 $X$ 上绝对段的一份原像，乘以 $u_h$ 在 $H^h(P_L)$ 的任一原像。后者存在，由光滑射影情形的 Hodge 退化即得。映射
$$
          (F^aP_X/F^{b+1})\otimes P_L
                            \longrightarrow F^aP_Z/F^{b+1}
$$
有定义，因为 $P_L$ 没有负形式次数。上同调总次为 $w+h=2b$。用 XVII 第四节取到 $\mathcal K$ 中一枚整类。上节投影恰回到给定向量。综上，**整群的实际像**正是 $I^w_{a,b}$，尚未取复线性张成。

## 三　代数数来源的单条检验

取
$$
               (w,a,b)=(2p,p,2p+1),\qquad
               (\ell,h)=(p+2,2p+2).
$$
令 $e$ 为 $X$ 上任一贝蒂有理 $(p,p)$ 类，$\mathrm{pr}:F^p\to F^p/F^{p+1}$。由主册 W1381，以下两件事等价。

* $e$ 是某张光滑射影 $k$ 簇的复化上的一枚有理霍奇类的态射拉回。
* $\mathrm{pr}(e)$ 在以上这一个 $\mathcal K$ 的读数经 $\mathrm{pr}$ 后的**复张成**内。

至多 $h^{p,p}(X)$ 枚整类足够，可先为所有 $e$ 共用取基。曲线只须一张，选取与 $e$ 无关。这里的复系数很重要，第一节映射的绝对像本身一般只有 $k$ 线性。此结论不表示任意有理输入都已通过检验，也不从代数数来源单独推出代数循环。
