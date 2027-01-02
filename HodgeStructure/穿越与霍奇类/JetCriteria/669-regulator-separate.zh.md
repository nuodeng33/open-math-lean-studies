# 对称总和被积分分部杀掉，单个节点保留非零

续 [667](./667-regulator-shift.zh.md)、[668](./668-regulator-torsion.zh.md)。取 $X=A/\langle h\rangle$，$Y=\pi(C)$，$\alpha$ 是平移不变形式 $\omega$ 的下降。$\pi$ 有限平展，故 $\alpha$ 消掉 $X$ 的所有代数曲线，且为非零实类。

## 一　每个可用的主除子总和均消失

取 $C$ 的 Green 函数 $G$ 及其平移不变的第一陈形式 $\mu$，使
$$
                         dd^cG=[C]-\mu .
$$
可在一份有平移不变曲率的线丛度量中取割出 $C$ 的截面的对数模，或用紧 Kähler 上的引理将任一度量修正为所需曲率。对任一 $a=a_j$，因横截性，$G(-+a)|_C$ 只有普通对数极点。按 $dd^c u_C=\omega|_C$，
$$
     \lambda_Y\!\left(\sum_{x\in I_j}e_{j,x}\right)
              =\int_C\big(G(z+a)-G(z-a)\big)\,\omega(z).
$$
右边为零。确实对光滑 $G_\epsilon$ 定义
$$
              I_\epsilon(a)=
                  \int_A G_\epsilon(z+a)\,\omega(z)\,
                                (\mu+dd^cG_\epsilon(z)).
$$
$\mu$ 一项与 $a$ 无关，余项分部积分再平移即有 $I_\epsilon(a)=I_\epsilon(-a)$。取平移卷积光滑化，则 $\mu+dd^cG_\epsilon$ 恰为 $[C]$ 的同一平移平均。故 $I_\epsilon(a)$ 是 $I(a')=\int_C G(z+a')\omega$ 在 $a$ 附近的平均。$I$ 在 $\pm a$ 连续，因为对数零点均横截，可逐个换成平移的 $\log|z|$ 加光滑项。取极限证得所言。

由 (668.1)，每一份 $K_Y^{\rm lin}$ 输入都被消去。因而以这张 $Y$ 为支撑的所有函数闭链，其实读数均为零。

## 二　确有节点不合

由 [667](./667-regulator-shift.zh.md) 的选取，仍有某一枚 $x,x+h\in C$ 使
$$
                    \lambda_Y(e_{1,x})=u_C(x)-u_C(x+h)\ne0.
$$
直接用 $C$ 参数化 $X$ 上的点族，识别这两点，就得到一张势不合的节点曲线。这里的点差在 $\operatorname{Pic}^0(C)$ 中必为非挠，也由 (668.1) 可见。

这个例子仅用实闭测试形式，且固定允许的扫过集。它不反驳允许扩大支撑时的任何全称判断，特别不反驳有理霍奇猜想。它精确地区分在同一支撑上用有理节点和用任意亏格节点的能力。
