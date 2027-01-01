# 一条实圈（十一）秩一谱模有非零读数时，紧化必须出现余维至多三的奇异集

沿 [第九份](./real-ring-IX.zh.md)，$Z=Z_0\times E$，$\dim Z=2N+1$。设 $D\subset Z$ 为一枚**整、正规、丰沛**的射影除子。在 $Z_0$ 含 $M$ 的某开部 $U$ 上，$D^\circ=D|_U\to U$ 有限。设 $\mathcal T$ 是 $D^\circ$ 上的泛秩一相干层，平坦于 $U$。将它推入光滑的 $U\times E$，以局部自由消解限制到 $S$。

**工作引理。** 若 $\int_C\operatorname{ch}_r(\mathcal T|_S)\ne0$，则

1. $\mathcal T$ 作为秩一反身层的除子类取闭包到 $D$ 后不可能为 Cartier。
2. 在 $D$ 上必有余维至多三的非析因位置，特别 $\operatorname{codim}_D\operatorname{Sing}(D)\le3$。

因此就这种固定的紧化条件和泛秩而言，[第十份](./real-ring-X.zh.md) 中的余维三不能提高。那里的 $\operatorname{Cl}(D)/\operatorname{Pic}(D)$ 还恰为一份 $\mathbf Z$。以下并未将任意矩阵的谱闭包假定为正规或丰沛。

## 一、一次限制即可消掉整张实圈

首先 $\operatorname{Pic}(Z)\to\operatorname{Pic}(D)$ 为同构。给出本情形的理由。补集 $Z-D$ 是光滑仿射，维数记作 $m=2N+1$。由仿射胞腔维数界和庞加莱对偶，
\[
            H^i(Z,D;\mathbf Z)=H_c^i(Z-D;\mathbf Z)=0\quad(i<m).
\]
第一、二次整上同调限制即同构。另一方面 $\mathcal O_Z(-D)$ 由 Serre 对偶和 Kodaira 消失，次数低于 $m$ 上同调全零，故 $H^i(\mathcal O)$ 以及限制映射在 $i=1,2$ 也给同构。由解析指数列与射影 GAGA 得 Picard 同构，不需 $D$ 光滑。

$\mathcal T$ 在 $D^\circ$ 上为极大 Cohen–Macaulay 模。确实在任一闭点，底的一组正则参数因平坦性仍在模上为正则列，长度已是支撑局部维数。向素点局部化也成立。特别它无挠、满足 $S_2$，在正规簇上为反身层。取其 Weil 除子类的一份代表，再在 $D$ 取闭包。

若这一闭包为 Cartier，则按上段有 $Z$ 上的线丛 $A$ 在 $D^\circ$ 上限制为 $\mathcal T$。此时把它推到 $U\times E$ 后的 $K$ 类就是
\[
                        [A]-[A(-D)]
\]
在该开部的限制。$Z$ 上所有二次类都只来自两因子本身，因为 $Z_0$ 单连通。因此上式的陈特征无椭圆一次项，沿 $C$ 积分为零，矛盾。这还说明更换闭包时加入任意边界 Weil 除子也不能得到 Cartier 类。

$D$ 是局部完全交，若其所有余维至多三的局部环均析因，Grothendieck 的 Samuel 定理给出整体局部析因，见 [SGA 2，XI，3.14](https://grothendiecksga.com/read/sga2/en/XI-3.html) 及 [Park–Popa 第三页](https://people.math.harvard.edu/~mpopa/papers/Q-fact.pdf#page=3) 中该结论的明确引述。此时全部 Weil 除子为 Cartier，违反前述结论。

## 二、构造中的缺口恰为一个整方向

用第十份的 $D,\widetilde D$。小解消在两边删去余维至少二的集后同构，故
\[
                \operatorname{Cl}(D)\simeq
                        \operatorname{Pic}(\widetilde D).
\]
后一项由环境射影丛的 Picard 群同构取得。逐刀用第一节的同一证明即可，因 $\widetilde D$ 的维数至少六。故
\[
                \operatorname{Cl}(D)
                    \simeq\operatorname{Pic}(Z)\oplus
                                        \mathbf Z\,[\mathcal O(1)] .
\]
前一份就是 $\operatorname{Pic}(D)$。而 $\mathcal T$ 在余秩一处扭上 $J^b$ 正是自然的一维商，因此对应于 $\mathcal O(1)$，模去环境线丛恰给生成元。

本页从一次真实谱模读出必要的复奇异性。没有从一个抽象的非 Cartier 类推出它一定给非零实圈读数。
