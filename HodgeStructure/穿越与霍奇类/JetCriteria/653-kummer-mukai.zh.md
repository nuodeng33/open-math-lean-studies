# 模空间到 K3 曲面的二十三位取回，统一消掉拟万有层的相似度

固定 $m\ge2$。令 $S$ 为射影 K3 曲面，$M=M_{S,H}(v)$ 是一份光滑射影的 $K3^{[m]}$ 型稳定层模空间，$v$ 本原，$H$ 对 $v$ 一般，$s=\langle v,v\rangle=2m-2$。假定 $D$ 倍的 $H^2(M,\mathbf Z)$ 体积有实际整循环。则 $S$ 的二十二位体积，乘以一份只依赖 $m,D$ 的整数，有实际整循环。这里体积均为未除阶乘的整基交替。

## 一　用一份固定纤维在 K 群中抵消扭转

记 $\widetilde H(S)=H^0\oplus H^2\oplus H^4$，配 Mukai 型。使用 [O’Grady、Yoshioka 的 Mukai 等距，见 Bayer–Macrì 定理 3.6、注 2.14](https://arxiv.org/pdf/1301.6968#page=15) 与 [Floccari 5.3](https://arxiv.org/pdf/2501.02315#page=24)，从拟万有层的归一陈特征及 $\sqrt{\operatorname{td}(S)}$，以 $v^\perp$ 在 $S$ 侧作 Mukai 配对，得到 $v^\perp\simeq H^2(M,\mathbf Z)$ 的整霍奇等距，整体号无关。

为了不让拟万有层的相似度进入分母，在稳定层的标量自同构 gerbe 上记扭万有层为 $\mathcal U$，固定一枚所参数化的层 $F_0$。设 $p,q$ 各为到 $S,M$ 的投影。普通完美类
$$
           L=\mathcal U\otimes^{\mathbf L}
                   q^* Rq_* R\mathcal Hom(\mathcal U,p^*F_0)
$$
降至 $S\times M$，因为两因子的标量权互为相反。也可逐张局部万有层计算，换万有层时相差的底线丛在两因子正好消去。右边来自底的复形有虚秩 $\chi(F,F_0)=-s$，由 K3 的 Riemann–Roch。用
$$
                      u=-\frac1s\operatorname{ch}(L)
                                       \sqrt{\operatorname{td}(S)}
$$
在 $M$ 侧零次得 $v$。二次部分 $u_2$ 与任一通常拟万有层给出的规范化二次部分只差 $v\otimes\beta$。例如把两者对应的底端反扭系数同时张上一份正秩正扭丛，变为普通底复形；归一陈特征只在底的一次陈类上有差。或者用投影公式比较两套张积，普通反扭丛一份可从拟万有层取得，正扭用其对偶。

据此对 $u_2$ 先在 $S$ 位置作正交投影
$$
                         x\longmapsto x-v\,\langle x,v\rangle/s .
$$
记投影后的张量为 $U\in v^\perp\otimes H^2(M)$，它对 $v^\perp$ 作 Mukai 配对恰给上述整等距。所用的 $v$ 的三档都是整代数类。正交投影由 $S$ 两端的点投影、恒等和 $v$ 的外积给出，配对的正负号由 Mukai 型固定。

## 二　读全二十三位

置 $q_M$ 为 $M$ 的 Beauville–Bogomolov 型。存在只依赖 $m$ 的非零有理数 $c_m$，对任意 $x,y\in H^2(M)$ 有
$$
                     \int_M xy\,\operatorname{td}_{2m-2}(M)
                                      =c_m q_M(x,y).
$$
由变形不变性及各变形霍奇圆的转动，这份形式只能与 $q_M$ 成比例，见 [648 第一节](./648-kummer-spin.zh.md) 的同一论证。非零性用 [Debarre，定理 3.3 后式 (5)](https://www.math.ens.psl.eu/~debarre/HKsurvey.pdf#page=16)，$\chi(M,L)=\binom{q_M(c_1L)/2+m+1}{m}$ 的线性项非零。相应 Todd 类是固定分母的有理代数类。

据此用 $U$ 的第二端配入 $x\in H^2(M)$，再除以 $c_m$，所得正是第一节等距的逆。作为循环操作，它只需在 $S\times M$ 上取 $u$ 按正交公式修正后的总类，乘上述 Todd 项，沿 $M$ 积分。$M$ 位置的输入是纯二次，故恰选 $u_2$ 部分，不需要一个另求的 $M$ 二次投影。$S$ 的三份次数可用一点与对角分开。所有算子的分母只来自 $s$、陈特征的低次阶乘、$c_m$ 及 Todd 多项式，和 $v$ 的坐标、$H$ 的次数无关。

对所给体积逐槽作此逆，在 $\widetilde H(S)^{\otimes23}$ 得 $v^\perp$ 的 $D$ 倍体积。另添一份 $v$，全二十四位作未除阶乘交替。因 Mukai 格幺模、$v$ 本原，所得正好是全体积的 $\pm D\cdot 23!\,s$ 倍。再将两处指定位置投到 $H^0,H^4$ 的系数，即得二次格体积的同一倍数。所有分量均由实际外积及指定双次数的推拉组合得到，最后取一份清除上述固定分母的整倍数即可。同样作用于与 $M$ 双有理的射影全纯辛模型时，可先用双有理图在二次上的实际整等距。
