# 六点标记把没有额外费用的秩二曲面核放在四行输入上

接 [69](./69-two-fifths.md)、[70](./70-all-centres.md)、[72](./72-four-kummer-tilt.md)，复用 [SpinGain 80](../SpinGain/80-crossed-coefficients.md) 与 [81](../SpinGain/81-beyond-five.md) 提取新增方向的思路。用**一组确定角度**，最终在单稳定丛上得到原五个满负轴加一个确定有理强度 $149/500$，经反射还可均匀分配。以下是几何手证，非 Lean 证明。

## 一 一枚具体的秩二核

沿用 [三秩核](./kummer-three-kernel.md) 的 $k=1$ 版本，$X=\operatorname{Km}(B)$，$M=jD_B$，$\Sigma=\sum E_a$，$e=(4M-\Sigma/2)/6$。曲面真实小偏移为
$$
      H_\delta=jT_B/\sqrt2-\delta(M+\Sigma)/(3\sqrt2),
                          \qquad 0<\delta\ll1 .
$$
它是丰沛射线，$M^2=-4$，且 $(M,H_\delta)=2(E_a,H_\delta)>0$。按 53 取 $v=M$，$\kappa=1/2$，这里要在给定的 $H_\delta$ 用它，故需另证稳定性。两号线无截面，因为拉回吹起后来自零 $T_B$ 度的非平凡线。由 Euler 数双向也无一次群，53 的核是
$$
            0\longrightarrow \mathcal O_y(M)
            \longrightarrow \mathcal K
            \longrightarrow I_\Delta\mathcal O_x(M)
            \longrightarrow0 .
$$
这里 $\Delta$ 指对角，$x,y$ 是 X 的输入和输出。扩张取相对恒等，对角处局部自由并给两向等价，见 53 第 1 节。

核在每个输入切片是唯一非平凡扩张
$0\to O\to\mathcal K_y\to I_y(M)\to0$。若有破坏稳定的饱和线，它在商端像非零，因而是 $O(M-D)$，D 有效，且 $(D,H_\delta)\le(M,H_\delta)/2$。若 D 含非例外不可约分支，则在 $H_0$ 的度数有统一正下界。把 $H_\delta$ 写成 $H_0$ 与固定 $H_{\delta_0}$ 的凸和可得矛盾。故 D 只可能是零或某个 $E_a$。零不可能，因为 $I_y$ 无截面。后者仅当 $y\in E_a$ 时给非零投影，且 $H^1(M-E_a)\to H^1(I_y M)$ 是同构。事实上 M 全无上同调，两边一次群由 $H^0(\mathcal O_{E_a}(M))\to H^0(k_y M)$ 给出，M 在 $E_a$ 限制平凡。用 Serre 对偶，商端这份投影不能提升到非平凡扩张。故所有输入切片稳定，也在任一充分近极化同时稳定。后者可用此论证的离散间隔，或对整份核用 53 的统一有界性。

反射 $R_M z=z+(M,z)M/2$ 固定 $H_0$ 及例外。$R_MH_\delta$ 亦丰沛，因为在 $T_B$ 上恰把 $D_B$ 偏移号翻转，仍是同样的正微扰。也可用交换椭圆坐标的自同构比较这两个具体类。允许再在该中心充分小改动。由 53 的乘积稳定性与同步去迹二陈判据，核在 $h,R_M h$ 两侧有射影超全纯联络，两方向每个切片都稳定。

## 二 六个符号和新的正交坐标

将 $B[2]$ 写为 $(u,v)$，每个椭圆二挠集用 $\{0,1,2,3\}$ 表示，运算按两位异或。取特征 $\chi(u,v)=(-1)^u$ 和 $Z=\tfrac14\sum\chi(a)E_a$。在恰有一个坐标为零的六点集上，令 $(0,1),(0,2),(1,0)$ 取正一，另三枚取负一，外面取零，得到 $\epsilon$。置
$$
        c=\sum_a\epsilon_a E_a,\qquad
             L_\pm^0=(c\pm M)/2.
$$
这两条都是整线。取椭圆原点线及其逆在原点取负、其它三点取正的自然反演号。$L_B^{\pm1}$ 的负点正是该六点。拉回到吹起后再扭 $\mathcal O(\sum\epsilon_aF_a)$，每个固定纤维符号变正，下降的线即 $L_\pm^0$。由 $\sum\epsilon=\sum\chi\epsilon=0$，$c$ 垂直 $e,Z$ 以及旧六面。并且 $c^2=-12$。

另取不同特征 $\xi(u,v)=(-1)^v$，置 $Y=\tfrac14\sum\xi(a)E_a$。同样有 $\sum\xi\epsilon=0$，故 Y 垂直 c，又因字符正交，它垂直原八面。$Y-Z$ 是真整线，等于仿射超平面 $\{\chi\ne\xi\}$ 的半和减掉其中一些完整的 $E_a$，半和的整性由二挠平坦线的反演标记给出，见 [全扩张](./kummer-three-six.md) 第 2 节。

第 72 份的左活动对乘积曲面中心是 Z。把 $\mathcal K$ 的输入扭
$$
                    L_-=L_-^0+Y-Z ,
$$
第二项实际出现的线记作 $L_+=L_+^0+Y-Z$。合在一起的剩余中心为
$$
      \boxed{\quad \lambda=Y+c/2\ \perp U_8,\qquad
                  n(\lambda)=-(\lambda,\lambda)/2=5/2 .\quad}
$$
此处 X 的原始八面为旧六面加 $e,Z$。先用 $Y-Z$ 的整线精确消去 Z 投影很重要，否则既不原始，也不能使用后面的读数。
