# 147　同一份稳定丛同时保留整 K 类差与每一阶延拓答案

设 $(X,L)$ 是光滑连通复射影极化 d 维簇，$d\ge3$。任取有限批凝聚层 $F_i$，其支撑余维至少二，允许含 $F_0=0$。存在同一整 Laurent 多项式 P 以及一批稳定秩 d 向量丛 $W_i$，行列式平凡，不同下标的 $W_i\otimes W_j^\vee$ 稳定，且

$$
             [W_i]=P(L)+[F_i]\ \text{于整 }K_0(X).
$$

对 $(X,L)$ 的**任意给定 Artin 极化变形**，$W_i$ 可延拓恰当 $F_i$ 可平坦延拓。同一 W 同时管所有阶次和所有方向。若 $F_i=\mathcal O_{Z_i}$，后一条件等价于闭子概形 $Z_i$ 在给定变形中的嵌入平坦延拓。此处不要求 $Z_i$ 光滑。

## 一　共同参数的取核链

取共同的奇数 l 充分大。对全部 $F_i$ 同时反复应用[146](./146-all-albanese.md)的取核，每一步的负扭 n 和截面数 M 对各 i 相同。令每次 n 为 d 的倍数。每次可选 M 足够大。因为 X 光滑，经过至少 d 次后所有层都已局部自由。其秩在同一步中相同，行列式均为同一 L 的 d 倍指数幂。这里使用了 $\operatorname{rk}F_i=0,\ \det F_i=\mathcal O_X$。无须让 $F_i$ 的 K 类本身相同。

第 l 步令上一步已经局部自由，并取 M 为上一步秩加 d。全局生成后一般 M 枚截面处处满射，坏条件的单点余维 $d+1$。令这一步得到的秩 d 丛张 L 的同一个幂使行列式平凡，记为 $B_i$。
于是对某整 Laurent 多项式 Q 和整数 b，
$$
                  [B_i]=Q(L)-[F_i]L^b .
$$
负号来自 l 为奇数。所有取核均保持延拓条件，极化幂扭转也保持。

固定一条高次完全交曲线 C。再取 u 充分大，以[134](../SpinCycle/134-kernels.md)的 $q=1,r=d$ 构造
$$
                V_i=\ker(\mathcal O_X^{2d}\to B_i(u))(u).
$$
若需按[146](./146-all-albanese.md)分开源线，则对 $\mathcal O_X^{2d}$ 的各位置作该篇规定的零次扭线，下式不变。由开性保持限制到 C 的稳定性，并继续保持可延拓条件。于是
$$
                  [V_i]=2d L^u-Q(L)L^{2u}+[F_i] L^v,\qquad
                       v=2u+b .
$$
取 u 大到 v 为很大的正整数。将 $V_i^\vee(v)$ 按[145 第三节](./145-exact.md)作除子修正，得
$$
       0\longrightarrow U_i\longrightarrow
           D_i=L^t\oplus V_i^\vee(v)
                    \longrightarrow R=L^{t+dv}\longrightarrow0 .     \tag{1}
$$
t 在 v 固定后再取充分大。第 145 份证明 $U_i$ 稳定秩 d、行列式平凡且所有不同下标的对偶张量稳定。最后置 $W_i=U_i^\vee$，则
$$
 [W_i]=L^{-t}-L^{-t-dv}+2d L^{u-v}-Q(L)L^{2u-v}+[F_i] .
$$
这给出了所求 K 类。还要核对最后的除子修正不会丢掉延拓障碍。

## 二　除子修正的逆向延拓

下文在 (1) 中去掉下标 i。对 t 充分大及 v 充分大，有

$$
 \operatorname{Ext}^1(D,R)=0,\qquad \operatorname{Ext}^2(R,D)=0,\qquad
 \operatorname{Ext}^1(L^t,V^\vee(v))=
              \operatorname{Ext}^1(V^\vee(v),L^t)=0 .
$$
第一项来自 $H^1(L^{dv})$ 和 $H^1(V(t+(d-1)v))$，第二项来自 $H^2(L^{-dv})$ 和 $H^2(V^\vee(-t-(d-1)v))$。用高次消失、Serre 对偶及 $d\ge3$。后两项同理。若 V 有延拓，第一项消失就让 (1) 的满射逐阶提升。

反过来，给定 $W=U^\vee$ 的一份延拓。使用对偶列
$$
                 0\to R^\vee\to D^\vee\to W\to0
$$
及其扩张类 $e\in\operatorname{Ext}^1(W,R^\vee)$。要把这份中央扩张与给定的 W 一起提升。假设已把这份列提升到 Artin 环 $A'$，要跨过小扩张 $A\to A'$，核为 I，而 $W_A$ 是给定的一步提升。

先选线丛 $(R^\vee)_A$，提升已有的 $(R^\vee)_{A'}$。可以这样做，因为 R 是极化幂，退扭以后只需提升中央拓扑零的线，见[138 第二节](../SpinCycle/138-lifting.md)的指数列论证。考虑
$$
0\to R^\vee\otimes I\to(R^\vee)_A\to(R^\vee)_{A'}\to0 .
$$
应用 $\operatorname{Hom}_{X_A}(W_A,-)$ 的导出正合列。原有 $A'$ 上的扩张类属于
$\operatorname{Ext}^1_{X_A}(W_A,(R^\vee)_{A'})$
，因为 $W_A$ 局部自由。其提升障碍是连接像，位于
$\operatorname{Ext}^2_X(W,R^\vee)\otimes I$。

改变线的提升，连接像改变一个 Yoneda 积 $\delta\circ e$，
$\delta\in\operatorname{Ext}^1_X(R^\vee,R^\vee)\otimes I$。这是因为线的变化就是把 $\delta$ 沿 $(R^\vee)_{A'}\to R^\vee$ 拉回后作 Baer 和，连接态射正是同该扩张作积。由中央对偶列有
$$
 \operatorname{Ext}^1(R^\vee,R^\vee)
    \xrightarrow{\ \circ e\ }\operatorname{Ext}^2(W,R^\vee)
       \to\operatorname{Ext}^2(D^\vee,R^\vee)
           =\operatorname{Ext}^2(R,D)=0 .
$$
故调整线后可使障碍恰为零，得到中项 $D^\vee$ 的一步延拓。逐次完成全部步骤。中央两项直和的非对角一次 Ext 全零，故由[139 第二节](../SpinCycle/139-visibility.md)的分裂论证，$V(-v)$ 也延拓。退扭即得 V。本节并未假设反推时扩张左端一直是指定的那一条极化幂。

## 三　把层换回闭子概形

若 $F=\mathcal O_Z$ 有平坦延拓，在每个局部点提升一个生成元，Nakayama 说明该层局部仍循环。局部将它写为结构层的商，此商的理想恰好是延拓层的零化子，因而在交叠处相容。由此得全局的闭子概形延拓，其结构层局部同构于原延拓层，故平坦。反向直接取结构层。此处并不需要 $H^1(\mathcal O_Z)=0$。
