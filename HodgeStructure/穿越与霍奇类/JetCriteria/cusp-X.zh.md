# 尖点整核（十）尖点的可提升一次读数等于射影曲线上导出截断的像

**工作手证，待复核。** 采用同组 motivic/jets 253–254 的过滤。取 $k=\overline{\mathbb Q}$，固定 $e\ge2$，任意含幺子代数 $R\subset k[t]/t^e$。取
$$
    B=k[t],\quad A=\{f\in B:f\bmod t^e\in R\},\quad I=t^eB,
   \quad B_n=B/I^n,\quad A_n=A/I^n,\quad L=B_1/R .
$$
$A_n$ 正是上述 254 的 $R_n$。把 $\operatorname{Spec}A$ 在无穷处补一枚光滑点得射影曲线 $C$，正规化为 $\mathbf P^1$。写 $D_{s+1}=\widehat{\mathrm{dR}}_{-/k}/F^{s+1}$。由正规化的结构层短正合列，有 $H^1(C,\mathcal O_C)=L$。则对每个 $s\ge1$，
$$
       \boxed{\quad
       P_s^\infty
          =\operatorname{im}\!\big[H^1 D_{s+1}(C)
                                 \to H^1(C,\mathcal O_C)\big]
                  \subseteq L .\quad}                               \tag{1}
$$
此处允许任意单支参数的指定有限局部数据，不假设关系为单项式或完全交。特别 $P_s^\infty$ 的含义已由**一张实际射影曲线**及单个有限的 Hodge 截断给出。

## 一　先说明有限截断中所取的次数

对一份有限代数 $D$，记 $E=HH(D/k)$ 为混合复形。按 253，$P_s(E)$ 先取次数一次负循环链模 $v^s$ 的边缘在 $HH_1(D/k)$ 的像，再用 254 的 $\pi$，即到 $B_1$ 的普通一形式上取原函数模 $R$。这里 $D=A_n$。该边缘像也是
$$
   \operatorname{im}\!\left[
       H^1(F^1D_{s+1}(A_n))\to
          H^1(\operatorname{gr}_F^1 D_{s+1}(A_n))=\Omega^1_{A_n/k}
                 \right].                                            \tag{2}
$$
直接在单纯多项式解消上用归一 HKR。模 $v^s$ 的各列编号 $0,\ldots,s-1$，要到第一列的普通一形式，只留第 $j$ 列形式次数 $1+j$ 的直和项。因为 Hochschild 内微分不改形式次数，Connes 加一，按此可作直和投影。该直和项的链次数一就是总上同调次数一，正为 (2) 的来源。第一列上 $HH_1=\Omega^1$，其它分量没有影响。不要求 $A_n$ 上导出截断等于普通微分截断。

## 二　在一个有限方块上读出原函数

令
$$
   Z_{n,s}=\operatorname{Fib}\!\left(
      D_{s+1}(\mathbf P^1)\oplus D_{s+1}(A_n)
                              \longrightarrow D_{s+1}(B_n)\right),
$$
箭头为两份限制之差，约定符号只影响整体负号。$s=0$ 时 $H^1 Z_{n,0}=B_n/A_n=L$，且 $H^1(\mathcal O_C)\to H^1 Z_{n,0}$ 是上述同构。对 $s\ge1$ 有
$$
   \operatorname{im}\big[H^1Z_{n,s}\to H^1 Z_{n,0}\big]
                              =P_s(HH(A_n/k)).                       \tag{3}
$$

确实 $H^1 D_{s+1}(\mathbf P^1)=0$，$H^1 D_{s+1}(B_n)=0$。后一句可由单个完全交关系 $t^{en}=0$ 的环境模型直接核对：
$$
        k[t]/(t^{en(s+1)})\xrightarrow{\,d\,}
                              (k[t]/t^{ens})\,dt .
$$
箭头满，核向 $B_n$ 的投影恰为常数。也可只用形式分次。$H^1(\operatorname{gr}_F^iD(B_n))$ 在 $i\ge2$ 由
$t^j dt\,r^{i-1}$ 给出，此处 $\partial r=en\ t^{en-1}dt$。这些由前一格的 Euler 对命中，故在截断的第一次微分后全部消去。

因此 $H^1Z_{n,s}$ 满到 $H^1D_{s+1}(A_n)$，而核来自 $H^0 D_{s+1}(B_n)$，在 $L$ 中为零。每份 $H^1 D_{s+1}(A_n)$ 类可选一份 $F^1$ 代表，因为 $A_n$ 仿射。取像于 $B_n$ 后为边界，在 $D_{s+1}(B_n)$ 内取一份零次原像 $u$。若该代表在 (2) 的像为 $\omega$，将 $u$ 降至 $\bar u\in B_n$，则在 $\Omega^1_{B_n/k}$ 中有
$$
                            d\bar u=\omega|_{B_n}.
$$
这是将边界式只投至形式次数零与一的普通截断所得。故 $\bar u$ 正是 $\omega|_{B_n}$ 的原函数，模常数唯一。把 $F^1$ 代表与这份同伦放入纤维模型，再投至 $s=0$ 时，前者消去，后者给出 $\bar u\bmod A_n$，也就是向 $B_1$ 限制的原函数模 $R$。它就是 (2) 后的 $\pi$。这证得 (3)，同时解释何以 $s$ 层负循环在 (1) 对应 $s+1$ 层的导出 de Rham。

## 三　从逐层方块到真实曲线

由 [Morrow 的 pro 切除，定理 0.5 及其后注释](https://arxiv.org/pdf/1404.4179#page=3)，
$$
                       H^jD_{s+1}(C)
                  \longrightarrow \{H^j Z_{n,s}\}_{n\ge1}
$$
是 pro 同构，其中左侧是常值系统。具体先在 $A\to B$ 上取共同理想 $I$ 的幂，两环诺特，故相对 Hochschild 同调 pro 同构。复形相对项负次数无同调，因为仿射商环在 $HH_0$ 上满。在特征零作单纯多项式解消及 HKR 后，每个固定形式次数给自然直和项，故此式对各份导出 de Rham 形式分次也成立。只用有限次过滤即得固定截断的相对同构。在原点外两面本来相同，用开覆盖下降添回无穷远点，取纤维正得所述结论。

将这个系统映到常值 $L=H^1 Z_{n,0}$，其 pro 像正是左边常值群的像。另一方面逐项像由 (3) 给出，它们在同一份有限维 $L$ 内形成降链，最终恒定，值即 $P_s^\infty$。因此 (1) 成立。特别没有从每层存在原像推出某一份代数化原像，所用的是整份同调上的 pro 同构。

## 四　两边每一阶都可同时严格

给定 $s\ge1$，取 [silent-XV](./silent-XV.zh.md) 的单支有理曲线，设该页参数 $a=s+1$。其系数可在 $k$ 中取，幂权为整，开平方的首项可在 $k$ 中选。一处的正规化有限，故局部环包含某个导子幂 $t^e k[[t]]$，以 $t$ 为在 $k$ 上选定的正规化坐标，从而给出本页的一份 $R$。该曲线的指定类 $\eta\in L$ 满足
$$
                         \eta\in P_s^\infty\setminus P_{s+1}^\infty .
$$
再用同组 motivic/jets 256 的 $X_s=E_t^{s-1}\times E_*^s$（该处 $t$ 表超越参数，与上面的正规化局部坐标无关），取
$$
                    z\in U_s(X_s)\setminus U_{s-1}(X_s).
$$
此处 $U_s$ 是 253 的绝对负循环被 $v^s$ 杀掉的零次边缘像。按 254，$z\otimes\eta$ 在仿射参数的核模型中被消去，若略去第 $s$ 级则不再被消去。确实一般地有
$$
 (\ HH_0(X/k)\otimes k\eta\ )\cap
   \sum_j U_j(X)\otimes P_j^\infty
                  = U_s(X)\otimes k\eta .
$$

只需取一枚消去 $P_{s+1}^\infty$ 并送 $\eta$ 到一的泛函。右包含反向由第 $s$ 项本身。仿射参数的正规化为整张仿射直线，常数以外没有 $K_1$ 单位贡献，实际沿归一化的 $K_1$ 项也由同伦不变性全来自 $X$。所以这个差异不会在扣除整像时消失。乘射影空间给出的回缩让 $\lfloor(\dim X+1)/2\rfloor$ 的最后一级在每个正维数都能真实发生。
