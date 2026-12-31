# 总空间紧化上的整类，压回环境时没有自由分母

设 $P$ 光滑连通复射影，$\dim P=M\ge3$，$L$ 很丰沛，$d\ge M+1$。记 $S$ 为完整光滑截面开集，$T$ 为 $S$ 某稠密开部的连通有限 étale 多截面，$D=\mathcal Y_T\subset A=P\times T$，$Y_t$ 为纤维。取光滑射影紧化 $\bar T,\bar D$，使 $D$ 保持不变，$\bar D\setminus D$ 为简单正规交叉，且 $f:D\to A$ 延伸到 $\bar f:\bar D\to\bar A=P\times\bar T$。

**工作结论。** 若给定
$$
       \bar z\in H^M(\bar D,\mathbb Z),\qquad
       a\in H^M(A,\mathbb Q),\qquad
                      f^*a=\bar z_{\mathbb Q}|_D ,
$$
则对每个 $t\in T$，
$$
                   a|_{P\times\{t\}}
                     \in\operatorname{im}\big(H^M(P,\mathbb Z)
                                          \to H^M(P,\mathbb Q)\big).       \tag{1}
$$
允许 $\bar z$ 既非霍奇向量也非支撑类。$M$ 可奇可偶。若 $d$ 足够大，[Nori 连通性](https://arxiv.org/pdf/math/0403150#page=1)在 $M,M+1\le2(M-1)$ 的范围使 $a$ 唯一存在。因此任意这类完整族的整类在光滑纤维上的限制，已经是环境整类的限制，至少在去挠格上如此。只使用 $\bar z$ 在**总空间光滑紧化**上的整延伸；不对单张纤维的任意类作此断言。

## 1　核不能改变原簇限制

由 $f^*a$ 权至多 $M$ 和权严格性，可取 $a_0\in W_M H^M(A,\mathbb Q)$ 有同一拉回。先证明 $k=a-a_0$ 的原簇限制为零。取 $\kappa\in H^M(A,D;\mathbb Q)$ 提升 $k$，在每份纤维上给相对有理读数。固定 $s\in S$ 在所用开部内，对所有标记分支上的读数求平均。平均读数在底的全部单值下不变，因为开部到完整光滑底的基本群满射。它在原簇的限制仍是同一个 $k_t$，因为 $T$ 连通、环境 $P$ 不动。

如下文的角环面整填充 $F$ 所示，某一 meridian 的 $(h-1)F$ 是一枚带符号的整杯盘。平均读数消掉了它，故也消掉所有共轭和全部整杯盘。由相对群的整生成，平均读数为零。因此 $k_t=0$。这里允许除以分支数，因为只为比较两份有理原像的限制。下文整性证明不使用这次平均。故可直接将 $a$ 换成 $a_0$，它由光滑开簇的最低权描述延伸到 $\bar A$。

## 2　模整读数只需整延伸

取 $\bar a\in H^M(\bar A,\mathbb Q)$ 延伸最低权的 $a$。记边界 $E=\bar D\setminus D$，则
$$
                \bar f^*\bar a-\bar z_\mathbb Q
                     \in \operatorname{im} H^M_E(\bar D,\mathbb Q).
$$
由权严格性可取 $u\in W_M H^M_E(\bar D,\mathbb Q)$ 实现这份差。按[第 62 份](../PeriodTest/62-integral-review.zh.md)的局部零值证明，$u$ 在任一适应小盘 $Q$ 的相对群 $H^M(Q,Q\setminus E;\mathbb Q)$ 中为零。因为它由各边界分量的 $H^{M-2}$ 的 Gysin 像给出，$M>2$ 时在该盘中全部消失。

选取奇异余链代表 $A_0,Z_0,U_0$，分别对应 $\bar a,\bar z,u$，其中 $Z_0$ 为整余链，$U_0$ 在 $D$ 上为零。取有理余链 $\psi$ 满足
$$
                    \delta\psi=\bar f^* A_0-Z_0-U_0.
$$
在 $(A,D)$ 上，$(A_0,\psi)$ 模整数即为相对闭余链，因 $Z_0$ 整且 $U_0$ 限制为零。它给每个纤维平坦的特征
$$
       \chi_t:H_M(P,Y_t;\mathbb Z)\to\mathbb Q/\mathbb Z,\qquad
            F\longmapsto A_0(F)-\psi(\partial F)\bmod\mathbb Z.       \tag{2}
$$

## 3　从一份整填充到整相对群

使用[第 84 份](./84-hypersurface-slant.zh.md)的基本局部族及[第 62 份](../PeriodTest/62-integral-review.zh.md)中向紧化收缩的角环面。对每个标记分支，取共同小参数与相应半径，使同一份 $F\in H_M(P,Y_t;\mathbb Z)$ 的边界 $T_0$ 为整角环面，且在 $\bar D$ 上落入一张适应小盘 $Q$。具体在 $\prod u_i=s^b$ 中选正权总和为 $b$、前 $M-1$ 个权与 $1$ 有理独立，比较到紧化射影坐标的各 Laurent 首项。最低权的所有主项有同一角字符，故全部射影比值一致趋于一个点。每个分支允许不同半径；同一球内乘积固定的对数半径凸，保证投到底层的 $F$ 不变。

在 $Q$ 中取 $T_0$ 的整填充 $F'$。可使整个 $Q$ 的像落入 $\bar A$ 中与 $F$ 同一可缩邻域，因此 $\bar f_*F'$ 与 $F$ 的差是该邻域内的整边界。代入 (2) 得
$$
       \chi_t(F)= A_0(\bar f_* F')-\psi(\partial F')
          \equiv Z_0(F')+U_0(F')=0\pmod{\mathbb Z}.
$$
最后一步用到 $Z_0$ 在**任何整链**上均给整数，$U_0$ 则因局部相对零类在 $F'$ 上读数为零。完全不必让 $F'$ 避开 $\bar z$ 的支撑。

每个分支有同一 $F$ 的零值。反向提升闭路即得任意单值像 $gF$ 在各分支上均为零。由与普通消失球的单交数及 Milnor 球中相对变换的切除，$(h-1)F$ 是一枚带符号整杯盘。全体共轭和一般铅笔给整相对群的全部生成元。故 $\chi_t=0$。对原簇的整闭链使用 (2)，$a_t$ 在每个整同调向量上为整数。泛系数定理即给 (1)。

本证明的实际输入是最低权环境延伸与总空间上的整余链。它给[下一份](./88-slant-integral.zh.md)所需的自由部分，未给任何被除掉的挠分量选择规范原像。
