# 辅助二次簇 I　任何次微分模恰当项都能在二层检出

**工作手证，待独立复核。** 取任一特征零域 $K$ 包含 $\overline{\mathbb Q}$，全部绝对微分相对 $\mathbb Q$。令 $p\ge2$，
$$
 t=p+1,\qquad N=2t,\qquad l=N-2=2p,\qquad a=N-1=2p+1 .
$$
用固定辅助空间
$$
   Q=\prod_{i=1}^t(\mathbf P^1\times\mathbf P^1),\quad
   D=\sum_i R_i,\qquad R_i=\{x_i=y_i\},\qquad K_Q=-2D .
$$
$s_i$ 为第 $i$ 对换位，$\chi$ 表每个 $s_i$ 都取负号。上标 $\chi$ 在有理向量空间上指同时反号部分。写 $G=\prod_i\mathrm{PGL}_2$ 在每对坐标中作相同变换。群作用只取常数点 $G(\overline{\mathbb Q})$，使对绝对微分的分解相容。以下均将 $Q,D$ 换底到 $K$，省略下标。

**结论。** 对每份 $w\in\Omega^l_{K/\mathbb Q}$，无须闭，有一列相容的整类 $z_m(w)\in K_0(mD)$，在每个约化分支上为零。给定阶 $m\ge2$，
$$
 \boxed{\ z_m(w)=0\quad\Longleftrightarrow\quad
             w\in d\Omega^{l-1}_{K/\mathbb Q}\ } .                       \tag{1}
$$
在 $m=1$ 恒为零。在 $m=2$，对应的第 $a$ 片负循环给出自然同构
$$
            HN_0^{(a)}(2D/\mathbb Q)^{\chi,G(\overline{\mathbb Q})}
                    \ \simeq\ \Omega^l_{K/\mathbb Q}/d\Omega^{l-1}_{K/\mathbb Q}.
                                                                         \tag{2}
$$
反向可由整 $K_0$ 的自然加法截面实现。这里不宣称整个整群的不变部分都没有挠元。

## 一　精确微分的构造

令 $\mathcal A$ 是沿 $D$ 完成的绝对环境 de Rham 复形，各次按导出完成理解。每一 $mD$ 的无过滤导出 de Rham 复形都由这一份 $\mathcal A$ 表示。其 $\chi$ 部分上同调为零。可对常数模型先用完成 de Rham 和 $D$ 的经典上同调比较：在各个非空分支交上至少有一个换位逐点固定，故由闭覆盖下降得全反号部分为零。也可用主线第 1252 份的对数负扭转模型。再按 $K$ 的基域微分数分层，在每个总次数仅有有限层。反号投影和逐层比较都成立。

取
$$
              \eta=\prod_i\big(c_1(\mathcal O_i(1,0))
                                     -c_1(\mathcal O_i(0,1))\big)
                             \in F^tH^N(Q)
$$
的一份 $\overline{\mathbb Q}$ 模型上的有过滤闭链，取全反号。它在无过滤的完成复形中有原像 $h$，即 $dh=\eta$，$h$ 可取在常数模型上且全反号。可用一份稳定仿射覆盖的总 Čech 复形，在有限商上计算后取导出逆极限。

定义
$$
                        v=d(w h)=w\eta+dw\cdot h .                       \tag{3}
$$
两项的环境形式次数都至少 $a=l+1$，故它在每个 $m$ 都是
$F^a\widehat{\mathrm{dR}}_{mD/\mathbb Q}$ 的 $2a$ 次闭链。原像 $wh$ 自己的形式次数可以只有 $l$，故不必在这一过滤中正合。用主线第 1246 份的整截面取 $z_m(w)=\sigma_{mD}(v)$。该截面关于限制自然，给出整相容性和所有约化分支上的零值。

这个类不依赖 $h$ 的选择。若 $\eta$ 的代表改变 $dc$，可取 $c$ 在 $F^t$，而相应 $h$ 的差为 $c+d b$，因为完成复形的反号部分无上同调。于是 $v$ 的差为 $d(wc-dw\cdot b)$，括号内两项的形式次数均至少 $a$。这也证明了 $G(\overline{\mathbb Q})$ 不变性。若 $w=d\theta$，则 $v=d(\theta\eta)$，而 $\theta\eta$ 的形式次数至少 $l-1+t\ge a$。故 $z_m$ 已经通过式 (1) 右侧的商群。


还有一条有用的整等式。对各 $s_i$ 不变的线丛 $L$，
$$
                       [L]z_m(w)=z_m(w).                                \tag{4}
$$
理由是所有更高的负循环片在反号部分消失。确实设 $j\ge N$，由于无过滤反号部分无上同调，
$$
      HN_0^{(j)}(mD/\mathbb Q)^\chi
           =\mathbb H^{2j-1}(\mathcal A/F_m^j)^\chi=0 .
$$
商复形只有 $0,\ldots,j-1$ 次，项支撑在维数 $N-1$ 的有限加厚上，$j+N-2<2j-1$。故 $(\operatorname{ch}^-(L)-1)v=0$，再用整截面的乘法相容性。注意乘一次陈类后目标是 $F^{a+1}$，仅凭 $wh$ 乘一次陈类的形式次数至少 $a$ 还不够；这里的维数论证补了这一格。

## 二　最高一行恰好能计算

仍由无过滤反号部分的消失，
$$
 HN_0^{(a)}(mD/\mathbb Q)^\chi
      =\mathbb H^{2a-1}(\mathcal A/F_m^a)^\chi .
$$
商复形第 $i<a$ 项为 $\Omega^i_{Q/\mathbb Q}$ 在 $m(a-i)D$ 上取系数。$2a-1=2N-3$ 恰为最高可能总次数，故所求就是
$$
  \operatorname{coker}\left[
       H^{N-1}\!\left(\Omega_{Q/\mathbb Q}^{l-1}|_{2mD}\right)
         \xrightarrow d
       H^{N-1}\!\left(\Omega_{Q/\mathbb Q}^l|_{mD}\right)
                         \right]^\chi .                                 \tag{5}
$$
还要排除高页微分：到最高右角的反向第 $j$ 条箭头若 $j\ge2$，其源的层上同调次数已超过 $N-1$，故不存在。

## 三　取不变部分后只有一种系数

按 $Q$ 的常数模型分解绝对微分。对相对形式次数 $0\le j\le l=N-2$ 及 $b>0$，
$$
       H^{N-1}(\Omega_{Q/K}^{j}|_{bD})
         = H^N(Q,\Omega_{Q/K}^{j}(-bD))
         = H^0(Q,\Omega_{Q/K}^{N-j}(bD))^\vee .
$$
第一步由 $\mathbf P^1$ 乘积的 $H^{N-1}$ 与 $H^N$ 在此 $j$ 范围都消失；第二步由 Serre 对偶。对一对 $\mathbf P^1\times\mathbf P^1$，单独看沿其对角 $R_i$ 极点至多 $b$ 的 $G_i$ 不变形式：

* 零次只有常数，在换位下为正号。
* 一次没有。两份分量的双次数是 $(b-2,b)$ 和 $(b,b-2)$，两边不同次的二元形式张量中没有对角 $\mathrm{SL}_2$ 不变量。
* 二次当 $b\ge2$ 时恰有一维，由
$$
                           \frac{dx_i\wedge dy_i}{(x_i-y_i)^2}
$$
张成。它在换位下为负号。$b=1$ 时无此形式。

也可在对角群的稠密开轨道上直接用稳定子检验。上面的有理形式定义在常数模型上。故全部换位反号且 $G$ 不变同时要求**每一槽都取二次**，即 $j=0$。这一块在 $b\ge2$ 时为一维，限制转移为同构。对 $b=1$ 则为零。

由于 $G$ 为约化群，且作用通过常数点和常数模型，式 (5) 取不变与取余核可以交换。详细说，先把每个固定相对系数空间视为 $\overline{\mathbb Q}$ 的有限维有理表示，再张上平凡作用的基域微分向量空间。每个向量都含在有限维表示内；对任何给定的不变像，取一个原像所在的有限维子表示，即可用约化性取不变原像。此理由不要求外微分是 $K$ 线性的。

于是式 (5) 在 $m\ge2$ 时只留下
$$
             \operatorname{coker}
               [\,d:\Omega^{l-1}_{K/\mathbb Q}\to\Omega^l_{K/\mathbb Q}\,].
$$
选择基底为上述各二形式外积的对偶，来自 $2mD$ 到 $mD$ 的限制系数为一。沿常数模型的微分不会从正相对次数降到零次，故不会引入任何别的关系。由此式 (2) 实际上对**全部 $m\ge2$** 成立，转移是恒等。

在 $m=2$ 时还有不经群不变的左逆。式 (5) 的相对次数零项为 $H^{N-1}(\mathcal O_{2D})=\overline{\mathbb Q}$ 换底，沿 $D$ 加厚的转移对其满射。因此直接投影到这一个系数就给出 $\Omega^l/d$，不必变动基域的常数。

## 四　构造的标量确实非零

在 (5) 中，式 (3) 对应的是 $wh$ 在商复形的像。唯一需要的是 $h$ 的形式零次部分在 $H^{N-1}(\mathcal O_{2D})$ 非零。这一点可以逐个二次曲面验算。

先在 $Q_i=\mathbf P^1\times\mathbf P^1$ 取 $R_i$ 的二层。$\eta_i$ 在 $F^1\widehat{\mathrm{dR}}_{2R_i}$ 的二次上同调像非零，因为它投到
$$
        H^1(R_i,\Omega^1_{Q_i}|_{R_i})
                       =H^1(\mathbf P^1,\mathcal O(-2))^{\oplus2}
$$
恰为 $(1,-1)$。该投影确是链映射，零次的 $I_{R_i}^2$ 微分模 $I_{R_i}$ 为零。故 $\eta_i$ 的反号紧支撑原像投到 $H^2(\mathcal O_{Q_i}(-2R_i))$ 非零。明确说，按主线第 1252 份用 $G_{2,i}=\Omega_{Q_i}^\bullet(\log R_i)(-2R_i)$ 代表紧支撑，投第零项。用
$$
    0\to\mathcal O(-2R_i)\to\mathcal O\to\mathcal O_{2R_i}\to0
$$
的连接将 $H^1(\mathcal O_{2R_i})$ 与 $H^2(\mathcal O(-2R_i))$ 识别，即为前面的负循环边界计算。非零性也等价于仿射二次曲面上的实球面对偶体积不零。

在全乘积上，
$$
           G_2=\Omega_Q^\bullet(\log D)(-2D)=\boxtimes_i G_{2,i}
$$
按总复形取。各反号紧支撑原像的外积映到 $\eta$。无过滤完成的反号部分为零，故它是 $\eta$ 的唯一反号紧支撑原像。第零项投影也是各自第零项的外积，因而在 $H^N(\mathcal O_Q(-2D))$ 中非零。再按上述连接得到 $h$ 的零次部分在 $H^{N-1}(\mathcal O_{2D})$ 非零。这个连接可在复形 $\operatorname{fib}(\Omega_Q^\bullet\to\widehat\Omega_Q^\bullet)$ 上逐项投影为 $\operatorname{fib}(\mathcal O_Q\to\mathcal O_{2D})$ 核对，至多差一个总符号。

故 (3) 在 (2) 下恰给 $[w]$ 乘一个固定非零代数数。按此将 (2) 归一化，便得 (1)。在 $m=1$，无 $G$ 不变反号顶片，故构造的负循环类和所选整类均为零。

**意义。** 若 $K=\mathbb C(X)$，$\dim X=l$，任何 $\omega\in\Omega^l_{K/\mathbb C}$ 可任取绝对提升 $w$。在复数底读数中它只留下 $[\omega]$，但实际的反号 $K$ 类还记得 $[w]$。若 $[\omega]=0$，通过取一份原函数的绝对提升再微分，可以选到 $[w]=0$。不应声称所有随意提升在此时都会给零。
