# 节点本原交八　把所有管关系直接写成一张限制图

沿[第七份](./node-primitive-VII.zh.md)，记两侧双交包含 $j:B\to D$，$k:B\to C$。设
$$
 P_B=H^{d-1}(B)/A H^{d-3}(B),\qquad
 P_Q=H^{d-1}(Q)/H_Q H^{d-3}(Q),
$$
其中 $H_Q$ 是例外二次曲面的超平面类。第二项是一维，由与 $\delta$ 的交数识别。以下允许有理系数，包括全部 Gysin 和取商。

**工作定理。** 沿第七份的两个圆丛，用同一 $D^\circ$ 的外边界取向。分别拉回、对偶后推到 $Y_t$，给出
$$
                 \Psi:P_B\oplus P_Q\longrightarrow H_d(Y_t).
$$
其在 $P_B$ 上等于 $\tau$（按所选取向），$P_Q$ 的像由孤立点的消失球 $\lambda$ 张成。精确有
$$
       \ker\Psi=
          \operatorname{im}\!\left[
               H^{d-1}(D)\xrightarrow{\;(\bar j^*,\bar i^*)\;}
                                    P_B\oplus P_Q\right] .             \tag{1}
$$
而且右边这张图的像是定义在 $P_B$ 的一个有理霍奇子结构上的**函数图**，投影到 $P_B$ 单射。因而 $\lambda\ne0$。第七份 (2) 第一式成立。

## 一　计算边界

对每个 $R=B,Q$，法圆丛的 Gysin 序列给
$$
     H^{d-3}(R)\to H^{d-1}(R)\to H^{d-1}(L_R)
                          \to H^{d-2}(R)\to H^d(R) .
$$
首末箭头均为乘法线第一陈类，等于相应丰沛类至多差号。末箭头由硬 Lefschetz 同构，故 $H_d(L_R)=P_R$，这里用边界上的 Poincaré 对偶。由第七份 (3)，从 $L_Q$ 进入 $M_o$ 得到的正是球面生成元的非零倍数。

两侧的开补上都有满射
$$
       H^{d-1}(D)\twoheadrightarrow H^{d-1}(D^\circ),\qquad
       H^{d-1}(C)\twoheadrightarrow H^{d-1}(C^\circ).
$$
以第一项为例，余核落在 $H^{d-2}(B)\oplus H^{d-2}(Q)$ 到 $H^d(D)$ 的 Gysin 核中。向两处拉回，交叉项因不交而为零，两对角项是刚才的硬 Lefschetz 同构（容许反号），故核零。第二项同理。

现在用每一带边界流形与其边界的长正合列，再用 Poincaré–Lefschetz 对偶，得
$$
 \begin{aligned}
   \ker[H_d(L_B)\oplus H_d(L_Q)\to H_d(D^\circ)]
                         &=\operatorname{im}(\bar j^*,\bar i^*),\\
   \ker[H_d(L_B)\to H_d(C^\circ)]
                         &=\operatorname{im}\bar k^*.
 \end{aligned}
$$
确实填充链在相对群 $H_{d+1}$，对偶是上述 $d-1$ 次，边界对应限制。第二式的整份取向号不改变其像。

在 Mayer–Vietoris 列的两边取 $D^\circ$ 和 $C^\circ\sqcup M_o$，沿领圈稍加厚即可。边界类先从 $D^\circ$ 一侧进入。它在 $Y_t$ 为零当且仅当能减去另一份边界类，使余差在 $D^\circ$ 中为零，所减的类在另一侧为零。由第七份 (3)，所减的类没有 $Q$ 项。故
$$
         \ker\Psi=\operatorname{im}(\bar j^*,\bar i^*)
                                +(\operatorname{im}\bar k^*,0).       \tag{2}
$$
这里没有再除以 $H_{d-1}$ 的粘合关系。

## 二　第二分量的贡献已经在第一分量出现

记 $p:D\to T$ 为自然映射。按 [Hamm–Lê 1.1.3(ii)](https://numdam.org/item/10.24033/bsmf.2023.pdf#page=5)，一般 $H$ 使光滑准射影开部 $W-\{o\}$ 可由 $B$ 添实维至少 $d$ 的胞腔达到同伦等价。故
$$
 H^{d-1}(D-Q)\hookrightarrow H^{d-1}(B),\qquad
 H^{d-3}(D-Q)\xrightarrow{\ \sim\ } H^{d-3}(B).
$$
特别 $j^*:H^{d-3}(D)\to H^{d-3}(B)$ 满，因为 $H^{d-4}(Q)=0$，可先在 $D$ 中用 Gysin 列；$d=3$ 时负次数按零。

由余维二吹起公式，$C$ 上 $H^{d-1}$ 来自 $H$ 上同次以及 $Z$ 上低两次。第一项由 $T$ 给满，拉到 $D$ 后在 $B$ 上读数相同，在 $Q$ 上因来自点且次数正而为零。
第二项按例外推前再与 $B$ 横截，给的是 $Z$ 到 $B$ 的 Gysin。因 $Z$ 为 $B$ 的很丰沛截面，$H^{d-3}(Z)$ 全由 $H^{d-3}(B)$ 限制。故该 Gysin 像就是乘 $(W+H)|_B$ 的像，可由 $D$ 上 $p^*[W+H]\,H^{d-3}(D)$ 给出，在 $Q$ 上仍为零。因此 (2) 的第二项在第一项内，得 (1)。

## 三　没有一条单独的球关系

若 $\bar j^*u=0$，在 $D$ 上减一项 $p^*A\,u_0$ 可令 $j^*u=0$，不改 $i^*u$，仍用上一节 $d-3$ 次满射。由开弱 Lefschetz，$u$ 在 $D-Q$ 上为零，故来自 $i_*H^{d-3}(Q)$。向 $Q$ 限制乘 $-H_Q$，所以 $\bar i^*u=0$。这证明函数图断言。两商和限制映射均在有理霍奇结构中取，故确是子霍奇结构及其上的态射。

由此 $\Psi|_{P_Q}$ 单射，$\lambda\ne0$。要使 $\lambda$ 在 $\tau$ 的像内，恰好需要 (1) 右边向 $P_Q$ 非零。这又等价于在 $D$ 上存在 $u$ 使 $\langle u,i_*\delta\rangle\ne0$，即 $\beta$ 同调非零。此时还可取 $u$ 为有理 $(h-1,h-1)$ 类，由可极化纯有理霍奇结构的半单性对满射到 $P_Q$ 分裂即可。这个选择仍未给出代数循环。
