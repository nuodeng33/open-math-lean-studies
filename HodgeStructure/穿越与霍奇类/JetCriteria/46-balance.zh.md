# 在同一包容簇上比较两份迹，截断精度消去全部剩余

沿用[第 45 份](./45-hilbert.zh.md)式 (6)。以下缩小 (1) 中的统一常数 $\varepsilon$。记
$$
                  H'=(t-1)B,\qquad i':H'\hookrightarrow X .
$$
固定 $c_0$ 使 $(\Omega_X^q)^\vee(c_0)$ 全局生成。由 $s\le Ce/d$、$e<\varepsilon m d^2$、$t-1\ge m/2$ 得
$$
 (t-1)d-(q+1)s\ge C_{X,L},\qquad
 (qs+c_0)s<(t-1)e,\qquad s<td,\qquad s^2<te .
 \tag{1}
$$
确实 $s\le C\varepsilon md$，$s^2\le C^2\varepsilon m e$，$c_0s\le c_0Ce/d$。只要取 $\varepsilon$ 充分小、$d$ 充分大，均与 $m$ 无关。

## 1　只保留 $W$ 的最大维数分量

令 $V$ 为 $X$ 中所有通过 $W$ 的环境 $s$ 次式的概形公共零集。则
$$
             Z_t\subset W\subset V,\qquad V_{\rm red}=W,
$$
且 $V$ 在 $W$ 的一般点约化。前一条由投影分离任一 $W$ 外点得到，见第 32 份第 3 节。后一条对 $W$ 取一般有限线性投影及各额外坐标首一方程，在 $W$ 的一般点全部对应偏导不为零，见第 31 份。故这些方程先在环境射影空间、再在 $X$ 中局部切出 $W$。这里无须 $W$ 处处光滑。

应用第 43 份，厚度取 $t$，公共零概形取 $V$，方程次数取 $s$，由 (1) 知允许。记 $A=\Omega_X^q$。其提升
$\theta_V\in\operatorname{Ext}^q_X(\mathcal O_V,A)$ 由第 43 份第 3 节唯一来自
$$
                  \theta_*\in\operatorname{Ext}^q_X(\mathcal O_W,A).
$$
由于 $\mathcal O_W$ 上 $f$ 为正规元，$Li'^*\mathcal O_W=\mathcal O_{W\cap H'}$。实际有
$$
      Li'^*\theta_*=
       \Theta_t\circ(\mathcal O_{W\cap H'}\twoheadrightarrow
                                     \mathcal O_{Z_{t-1}}).
 \tag{2}
$$
证明时两边先前接 $Li'^*\mathcal O_V\to Li'^*\mathcal O_W$，即为第 43 份式 (3)。该前接对目标 $A_{H'}[q]$ 单射，因为
$J=\ker(\mathcal O_V\to\mathcal O_W)$ 支撑维数至多 $k$。$Li'^*J[1]$ 在 $H'$ 上的支撑余维至少 $q$，上同调仅在次数 $\le-1$，用第 43 份 (4) 即可。

## 2　用 $W$ 自身的迹作比较标准

$X$ 光滑，所以 $\mathcal O_W$ 在 $X$ 上完美。按第 43 份第 1 节的相同规范，直接在 $X$ 上取 Atiyah 的第 $q$ 次幂、乘法及第一槽的迹，得
$$
                   \theta_W\in\operatorname{Ext}^q_X(\mathcal O_W,A).
$$

在 $Z$ 的一般点 $\eta$ 附近，有 $W\cap tB=Z_t$。确实 $W$ 在该处正则，$f$ 为参数，且已知 $Z_t\subset W$；模 $f^t$ 后两份长度同为 $t$。故 (2) 右侧在该处与 $Li'^*\theta_W$ 一致。这里的比较可取 $X$ 上 $\mathcal O_W$ 的局部自由分辨，先限制到 $tB$，再到 $H'$。第一步无额外 Tor。逐项主部列由自然性在微分系数 $\Omega_X^1\to\Omega_{tB}^1$ 下对应，再到 $H'$ 后系数映射已为同构。复形的 Atiyah 类也可直接由两个投影取一阶主部，或者用第 30 份第 1 节的局部分裂及微分交换差计算；同一构造在开限制和准同构下相容。导出张量乘法和对偶取迹随限制相容。特别比较的是**前接单位之前的态射**，没有从局部上同调数值相同推断两份态射相同。

令 $\psi=\theta_*-\theta_W$。在 $\eta$ 处对 $A(-(t-1)B)\to A\to i'_* A_{H'}$ 用长正合列及导出伴随，得
$$
        \psi_\eta\in f^{t-1}\operatorname{Ext}^q_X(\mathcal O_W,A)_\eta .
 \tag{3}
$$

## 3　截断阶超过可能的零点次数

取 $q$ 份通过 $W$ 的 $s$ 次方程，在 $W$ 的一般点切出 $W$，记其 Koszul 复形为 $K_s$，共同零概形为 $J_s$。其余位置无需正则。自然增广 $K_s\to\mathcal O_W$ 给出层态射
$$
 \mathcal E xt_X^q(\mathcal O_W,A)\to
       \mathcal H^q R\mathcal H om(K_s,A)
        = A(qs)|_{J_s}\longrightarrow A(qs)|_W .
$$
中间的公式只取 Koszul 对偶复形的最末上同调。表示基固定后上述复合在 $W$ 一般点同构。由第 43 份第 3 节，$\psi$ 若非零，则相应截面在 $W$ 一般点非零。再配对一份 $(\Omega_X^q)^\vee(c_0)$ 的全局截面，得到 $\mathcal O_W(qs+c_0)$ 的非零截面。由 (3)，它在 $W$ 的素除子 $Z$ 一般点消失至少 $t-1$ 阶。此处 $W$ 光滑且 $f$ 为横向参数。因此
$$
                        (qs+c_0)s\ge(t-1)e ,
$$
与 (1) 矛盾。故 $\theta_*=\theta_W$。

## 4　从迹相等到实际截面

在 (2) 代入刚证的等式并前接单位，得 $\mathcal O_W$ 和 $\mathcal O_{Z_t}$ 在 $H'$ 上给同一个普通读数。再限制到 $B$，把 $A|_B$ 送到 $\Omega_B^q$，得
$$
                         [W\cap B]=[Z].
$$
左侧无高 Tor 用 $f$ 在 $W$ 上正规，右侧用横向正则列。两份结构层的第 $q$ 项都是相应基本循环。故 $sd=e$，有效交循环中已有 $Z$ 一份，不能有任何其它分量。

正规化 $\nu:\bar W\to W$ 满足 $S_2$，故 $\bar W$ 上的 Cartier 截面 $(f=0)$ 没有嵌入分量。其每个分量都支配 $Z$，因正规化有限。泛点处已为同构且交约化，故这个截面整，有限双有理到光滑 $Z$，必同构。模 $f$ 后 $\mathcal O_W$ 已满射到 $\mathcal O_Z$，故 $\nu_*\mathcal O_{\bar W}/\mathcal O_W$ 模 $f$ 为零。由 Nakayama，$W$ 沿 $B$ 正规，$W\cap B=Z$ 为概形等式，$W$ 沿 $Z$ 光滑并横截。

最后，$W$ 的每份 $s$ 次方程已经在 $Z_t$ 上为零。因 $s<td$，沿 $Z_m$ 的剩余各片 $\mathcal O_Z(s-jd)$ 对 $t\le j<m$ 都无截面。故这些方程在 $Z_m$ 上也为零，在 $Z$ 一般点附近只要它们生成 $I_W$ 即可。具体地，取该处一枚光滑闭点 $z$，选择有限线性投影到 $\mathbb P^r$，在 $z$ 处非分歧。可使过 $z$ 的投影纤维与 $W$ 的其余交点有限且都可由每一份额外的一般坐标与 $z$ 分开。对每个坐标取首一方程，因 $z$ 属于单支、非分歧且坐标值与其它点不同，对应偏导非零。故这些方程在 $z$ 附近生成 $I_W$。也可将投影纤维选择为与 $W$ 横截的一般过 $z$ 线性子空间，再选其中不碰 $W$ 的投影中心。如此得到 $Z_m\subset W$，由无嵌入点从开部推至全体。比较各层 $\mathcal O_Z(-jd)$，即得 $W\cap mB=Z_m$。

唯一性可直接看任何另一份解 $W'$。其次数也是 $s$，其每一份 $s$ 次方程在 $Z_m=W\cap mB$ 上为零，在 $W$ 上因 $s<md$ 必恒零。所有这些方程的零集是 $W'$，故 $W=W'$。
