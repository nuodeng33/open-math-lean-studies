# 06　周期二的真实秩八扭曲丛

本篇处理代数对象。设 $X$ 为复射影 $K3^{[2]}$ 型四维簇，$[b/2]$ 为周期二类。沿用 [01](./01-lattice.md) 的格与标记。

**充分条件。** 若存在 $n\in N$ 使 $w=b+n$ 满足
$$
 Q(w)\equiv1\bmod2,\qquad w\not\equiv\delta\bmod2L ,
\tag{1}
$$
则 $X$ 上有一份 $[b/2]$ 扭曲的秩八代数向量丛。若另有 $(b,T)$ 含奇数，$\bar\delta\notin\bar N$，$\mathrm{rk}\,T\ge3$，$\operatorname{End}_{\rm Hdg}(T_\mathbb Q)=\mathbb Q$，则该类完全可见，因此 [05](./05-unified.md) 的下界给出
$$
                        i_{\rm alg}=i_H=8 .
$$
这里要对“完全可见”另验 $\bar b\notin\bar N+\bar\delta$，因为 $w$ 避开单个向量 $\bar\delta$ 不排除另一枚整除子平移将它送到根基。下文的两个等号例子都直接用超越配对一核验这一条。

## 1　几何输入与原文适用范围

取 $\mathrm{Pic}(S)=\mathbb Z H$、$H^2=4$ 的 K3 曲面。希尔伯特平方的半例外类写作 $\delta_S$。对任意平行移动
$$
 \psi:H^2(S^{[2]},\mathbb Z)\longrightarrow H^2(X,\mathbb Z),
$$
存在一份秩八扭曲向量丛，扭曲类为
$$
 \left[\psi\left(\frac{\delta_S-H}2\right)\right].
\tag{2}
$$
此处 $H$ 也记它在希尔伯特平方上的像。说明为什么可用这个几何输入很重要。[Hotchkiss–Maulik–Shen–Yin–Zhang 的命题 1.2](https://arxiv.org/pdf/2502.09774#page=7) 给出了这个构造的计算格式，但其第一节起首有针对目标周期的互素总假设。故这里直接用 [Markman 的原定理](https://arxiv.org/pdf/2204.00516) 及其证明中的 Azumaya 代数延拓，不借该互素假设下的指数定理。

* 用 Markman 第八节开头的 $r=2,s=1$。向量 $(2,H,1)$ 本原迷向，$\gcd(2,1)=1$。相应 K3 模空间 $M$ 与 $S$ 的乘积上有秩二通用丛 $\mathcal U$。其希尔伯特平方核在 $M^{[2]}\times S^{[2]}$ 上秩 $2!\cdot2^2=8$。第二侧一陈除以秩，由 [第七节式 (7.11)](https://arxiv.org/pdf/2204.00516#page=33) 正是 $H/2-\delta_S/2$。
* [引理 5.14](https://arxiv.org/pdf/2204.00516#page=25) 保证相应连通分支向各自带标记模空间的投影满射。取目标的标记使第二侧平行移动为 $\psi$。用 [定理 8.4 及其前两引理](https://arxiv.org/pdf/2204.00516#page=37) 通过第二侧 Picard 秩零的 K3 变形接入命题 5.21。所需的是 [命题 5.21 证明的第二步](https://arxiv.org/pdf/2204.00516#page=28) 中变形实际 $\operatorname{End}$ 代数的结论，单用“相容核存在”的表述不足以锁定秩和扭曲类。初始至 Picard 秩零这段由第八节在双扭曲情形的相对构造给出。故取得的射影丛全程保持秩八的射影线性群。
* 射影丛提升到 $\operatorname{SL}_8$ 的障碍在 $H^2(-,\mu_8)$ 中平行移动。起点为线性丛射影化，故该障碍为 $-c_1\bmod 8$，反向惯例对本例相同。限制到第一因子的一点后，第二侧的 Brauer 像恰为 (2)。也可参见 [Bottini–Huybrechts 的同一边界计算](https://arxiv.org/pdf/2512.15131#page=24)。目标 $X$ 射影，所得全纯 Azumaya 代数及其乘法由 GAGA 代数化，给出实际秩八扭曲向量丛。

## 2　把任意 (1) 的余类送到这枚核上

$\bar w+\bar\delta$ 是非零二次值为零的向量。先把它送到 $\bar\Lambda$。写成 $\bar z+\epsilon\bar\delta$。当 $\epsilon=0$ 时无需变动。否则 $\bar z\ne0$，取 $\Lambda$ 中一枚迷向 $e$ 满足 $(z,e)$ 奇。它存在，因为 $\Lambda$ 幺模并由迷向向量生成。用 Eichler 变换
$$
 \tau(x)=x-(\delta,x)e+(e,x)\delta+(e,x)e .
$$
它保交型且实上连于恒等，$\tau(\delta)=\delta+2e$，$\tau(\bar z+\bar\delta)$ 落入 $\bar\Lambda$。记所得非零迷向向量为 $\bar l$。

选择本原迷向 $e_0$ 满足 $(e_0,l)$ 奇，补成双曲基 $e_0,f_0$。以 $\Lambda=U\perp U^\perp$ 表示 $\bar l=\bar a\bar e_0+\bar f_0+\bar z_0$。取 $z_0\in U^\perp$ 提升，置
$$
 l_0=(2-Q(z_0))e_0+f_0+z_0 .
$$
则 $Q(l_0)=2$，$l_0$ 本原，且 $l_0\equiv l\bmod2$。由 K3 周期映射可取 Picard 秩一的曲面 $S$ 使 $H$ 对应于 $\pm l_0$，符号按丰沛方向选。沿希尔伯特平方标记再施以所用变换的逆，必要时改变取向。可在 $l_0^\perp\cap\Lambda$ 内用平方二的反射改变取向，例如先用幺模 K3 格的 Eichler 判据把 $l_0$ 送入一份 $U$，再取另一份 $U$ 的正根。因 $K3^{[2]}$ 的二阶单值群为 $O^+(L)$，这是可选的平行移动，见 [Debarre 综述中 Markman 单值定理](https://perso.imj-prg.fr/wp-content/uploads/debarre-pub/HKsurvey.pdf#page=29)。最后 $\psi(\delta_S-H)\equiv w\bmod2$，由 (2) 得证。

## 3　两个具体例子

主卷第 857 份中 $N=\mathbb Z\lambda$，$\lambda=u_1+5u_2$，$b=v_1+v_2$，$Q(b)=1$。取 $H=2v_1+v_2,\ e=v_1$。第二节的变换直接给出
$$
 \psi(\delta_S)=\delta+2v_1,\qquad
 \psi(H)=\delta+3v_1+v_2,\qquad
 \psi(\delta_S-H)=-b.
$$
且 $(b,v_2)=1$，所以 (2) 取得主卷第 857 份的周期二等号。

[Belmans–Hotchkiss 定理 9 的例子](https://arxiv.org/pdf/2608.09436#page=7) 中 $\lambda=u_1+u_2,\ b=v_1$。取 $w=v_1+\lambda$ 则 $Q(w)=1$，$\bar w\ne\bar\delta$。$(b,v_2)=1$ 仍成立。由本篇取得代数上界八，与该文霍奇下界相等。
