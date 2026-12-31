# 每个普通节点给出一枚实际非挠读数，且没有漏掉其它有理来源

设 $M$ 为光滑连通复射影 $m=2n\ge4$ 维簇，$H$ 很丰沛，$r\ge1$ 固定，$d$ 充分大。在 $|dH|$ 中取恰有 $r$ 个普通节点而无其它奇点的很一般成员 $Y$。记 $\Sigma$ 为节点集，$A=\operatorname{Bl}_\Sigma M$，$b:A\to M$，$T\subset A$ 为严格变换，$i$ 为包含，$E_j$ 为例外除子，$Q_j=T\cap E_j$ 为光滑偶维二次曲面。此页为依赖第 54–56 页的手证。

**结论。** 在每个 $Q_j$ 的两族最大平面各取一枚 $L_j^\pm\simeq\mathbb P^{n-1}$，令 $R_j=L_j^+-L_j^-$。记
$$
 V=H^{m-1}(T,\mathbb Q)/i^*H^{m-1}(A,\mathbb Q),\qquad
 J_{\rm red,\mathbb Q}=V_\mathbb C/(F^n V_\mathbb C+V),
$$
并记 $P_{\rm alg}$ 为 $H^m(M,\mathbb Q)$ 中**已有有理代数代表**且被 $c_1(H)$ 消去的子空间。则
$$
 \begin{aligned}
 P_{\rm alg}\oplus\mathbb Q^r
     &\ \xrightarrow{\sim}\
       \operatorname{im}\big(\operatorname{AJ}_{\rm red,\mathbb Q}:
                     \mathrm{CH}^n(T)_{\mathbb Q,\rm hom}
                            \to J_{\rm red,\mathbb Q}\big),\\
 (\mu,t_1,\ldots,t_r)&\longmapsto
       \operatorname{AJ}_{\rm red,\mathbb Q}
                  \left(i^*b^*Z_\mu+\sum_j t_j R_j\right).
 \end{aligned}                                                     \tag{1}
$$
这里 $Z_\mu$ 可取任一代数代表。特别在 $M=\mathbb P^{2n}$ 时，**全部 Abel–Jacobi 像模挠再有理化**恰为 $r$ 维，给出这 $r$ 枚实际循环的独立基。不声称没有额外整分母或挠元。$M$ 一般时还除去环境中间雅可比。公式没有把未知霍奇类先放入代数部分。

## 1　移去所有节点后的惟一提升

记 $D=\bigcup_j Q_j,\ E=\bigcup_j E_j$。对 $Y^\circ=T\setminus D$ 中一枚维数至多 $n-1$ 的闭支撑 $C^\circ$，令
$$
 K^\circ_C=H^m(M\setminus\Sigma,Y^\circ\setminus C^\circ),\qquad
 K^\circ_\varnothing=H^m(M\setminus\Sigma,Y^\circ).
$$
有 $H^{m-1}_{C^\circ}(Y^\circ)=0$。每一份整或有理循环边界 $\beta$ 在 $K^\circ_C$ 有一份惟一的有理 $(n,n)$ 提升，其绝对投影 $\mu$ 属于 $H^m(M)$ 且有理代数。

先证惟一。第 55–56 页给出 $K^\circ_\varnothing$ 的平坦截面在任意光滑换底上都为零。因此很一般点该群没有非零有理 $(n,n)$ 向量。这里用 [Brosnan–Pearlstein–Schnell 的混合霍奇轨迹代数性](https://arxiv.org/abs/1002.4422)，或在权 $m$ 上先用纯的轨迹定理再看可容许正规函数零集。存在性和代数性可按以下总空间论证取得。

取循环在相对 Hilbert 层上的铺开，必要时先在 $T$ 的紧族上作，再删去 $D$。由可数分层和很一般参数，允许将标记层缩小到向单节点数固定的光滑参数层光滑的部分。若 $C^\circ$ 有多份分量一并标记。取总空间上这批循环的支撑基本类。忘支撑后，由第 56 页的同构，其类来自总原簇。用相对上同调的三元组，连同同一同构在低一次的满性，得到相对提升。更明确地，低于 $m$ 的相对总群为零，$m$ 次相对总群亦为零，$m+1$ 次相对总群单射进纤维全局截面。支撑类的连接在各纤维为零，故在总空间为零，且总提升惟一。由混合霍奇结构严格性它仍为霍奇类。限到纤维即得所需提升，绝对投影随标记层平坦，因 $M$ 固定而为常值。

为证代数性，按序标记节点，再切一份有限 étale 多截面，在参数开部取总循环迹并除以次数。记有序相异节点配置为 $P\subset M^r$。参数空间是一张在 $P$ 上的射影丛的开部，其丛由指定点处消失到二阶的方程组成。未落在标记点上的普遍关联本身又是
$$
       \{(\underline{x},y)\in P\times M:
                                   y\notin\{x_1,\ldots,x_r\}\}
$$
上的射影丛，因为另加一点的取值条件仍满。把总迹循环在这份射影丛上闭合。射影丛公式给各系数为底上的有理代数类。在原参数空间取一张固定方程系数非零的仿射图，参数超平面类消失。故总迹等于零次系数的拉回。该系数可先在 $P\times M$ 上取闭包，因为去掉的图为余维 $m$。对完整的**移动节点**参数开部用第 56 页同构的单射性，再限制到参数点，得到 $\mu$ 正是这个代数系数的限制。此处不能先固定节点再假定同样的单射性。

## 2　恢复闭对，只可能多出例外二次曲面的差

把 $C^\circ$ 的闭包和 $D$ 合并为 $C$。记
$$
               K_C=H^m(A,T\setminus C).
$$
相对对与支撑的长正合列给
$$
      H^{m-2}(E)(-1)\longrightarrow K_C
         \longrightarrow K_C^\circ\longrightarrow H^{m-1}(E)(-1)=0 .
$$
第一项到 $H^m(A)$ 正好是各例外直和项，故为单射。因而 $K_C$ 中绝对投影属于 $b^*H^m(M)$ 的子混合霍奇结构与 $K_C^\circ$ 同构。第 1 节所得提升可惟一提升回这份子结构，绝对投影为 $b^*\mu$。

设现在 $Z$ 是 $T$ 上同调为零的有理循环，$C$ 包含其支撑。取 $\beta$ 为其删去 $D$ 后的支撑类。提升回闭对的带支撑分量必为
$$
              \beta_Z+\sum_j (a_j[L_j^+]+b_j[L_j^-]) .
$$
因为差在 $T\setminus D$ 上的相应支撑群中为零，故来自 $\bigoplus_j H^{m-2}(Q_j)(-1)$，各项由两族平面生成。忘支撑得到 $i^* b^*\mu$。推到原簇 $M$ 时，例外项均为零，故 $d\,c_1(H)\mu=0$。于是 $b^*\mu$ 被 $[T]=d b^*c_1(H)-2[E]$ 消去。$T$ 在 $A$ 上为充分大次数的丰沛除子，由弱 Lefschetz 对偶，$i_*:H^m(T)\to H^{m+2}(A)$ 单射，故 $i^*b^*\mu=0$。将各例外项推到 $A$，不同 $j$ 落在独立的例外直和因子，同一 $j$ 两个平面给同一个非零类。故 $a_j+b_j=0$。这也直接说明每个 $R_j$ 在 $T$ 上同调为零。若用整系数，上述最后一项同调零亦由整弱 Lefschetz 对偶成立。

## 3　读数比较及独立性

对于一份实际有理同调零循环 $B$，把支撑并入 $C$，有
$$
 \operatorname{AJ}_{\rm red,\mathbb Q}(B)=0
   \ \Longleftrightarrow\
  \beta_B\ \text{在 }K_C\text{ 中有绝对投影为零的有理霍奇提升}.   \tag{2}
$$
这里正文的 $C$ 包含高维的 $D$，须检验遗漏项。$H^{m-1}_D(T)$ 是 $H^{m-3}(D)(-1)=0$，$H^{m-1}_{C^\circ}(T\setminus D)=0$，所以 $H^{m-1}_C(T)=0$。因而
$$
   0\to H^{m-1}(T)\to H^{m-1}(T\setminus C)
                \to \ker(H_C^m(T)\to H^m(T))\to0 .
$$
对 $\beta_B$ 拉回此扩张再将左项除以 $i^*H^{m-1}(A)$，其扩张类正是约化 Abel–Jacobi 读数，见第 29 页的 [Carlson 公式与积分的比较](https://www.math.purdue.edu/~zhan4740/Thesis.pdf#page=56)。先用实际小支撑再扩大到 $C$ 不改变读数，由两份正合列的自然性。约去环境后的中项恰为 $K_C$ 内绝对投影为零的部分。故得 (2)。

对于 $\mu\in P_{\rm alg}$，选择代表与 $T$ 适当相交，先取 $M$ 上避开全部标记点的代表即可。其支撑类给 $K_C$ 中绝对投影为 $b^*\mu$ 的实际提升。不同代表的差由 (2) 读零。第 2 节所得提升减去这一实际提升后，绝对投影为零，边界为 $\beta_Z+\sum a_j\beta_{R_j}-\beta_{i^*b^*Z_\mu}$。由 (2) 得到满性。

反之若 (1) 中一份组合读零，先取 (2) 的霍奇提升，再减去实际的 $Z_\mu$ 提升，余项的边界只支撑于 $D$，绝对投影为 $-b^*\mu$。由三元组正合性，这份余项来自 $K_D$，且提升仍为有理霍奇类，因 $H^{m-1}_{C^\circ}(T\setminus D)=0$ 给单射。第 2 节的子结构同构把它送到 $K^\circ_\varnothing$，后者在很一般点没有任何非零有理霍奇类。故 $\mu=0$，且在 $H^m_D(T)$ 中 $\sum t_j [R_j]=0$。每个 $Q_j$ 的两族平面在其中独立，得全部 $t_j=0$，完成 (1)。

这给出一批从普通节点直接制造的非挠循环。在一般原簇上它们与原始代数方向独立，不能将新的 $r$ 维计入未知原始霍奇方向的代数实现。
