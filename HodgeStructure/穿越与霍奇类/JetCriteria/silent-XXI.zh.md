# 一枚普通椭圆尖点上，绝对负循环全零恰好检出水平来源

**独立工作手证，待复核。** 接主册 W1380–1385。取 $k=\overline{\mathbb Q}$，预先在 $k$ 上选椭圆曲线 $E$、点 $o$、定义在 $k$ 上的局部参数 $s$，并将 $2o$ 捏成一点得到 $T$，正规化为 $\rho:E\to T$。以下 $X$ 是任意光滑连通复射影簇。与 $X$ 作积均在 $k$ 上，用 $T,E$ 的复化理解为复数底的积。令 $\eta=\partial s$ 为 $U(T,E)$ 的指定 $k$ 模型基向量。取 $\omega\in H^0(E,\Omega^1_{E/k})$ 使 $\omega(o)=ds$，固定连接方向使 W1385 第一节中的像为 $\eta$。

定义整群
$$
 \mathcal N_X=\{x\in K_0(X\times T):
       \rho^*x=0\text{ 于 } K_0(X\times E),\
       \operatorname{ch}^-(x)=0\text{ 于 } HN_0(X\times T/\mathbb Q)\}.
$$
后一项是**绝对有理数底上的整个负循环类为零**，没有投掉任一权，也没有取相对负循环类的零。用 W1382 的完整一阶读数写
$$
                   R_p(x)=r_p(x)\otimes_{\mathbb C}\eta .
$$

**定理。** $H^w=H^w_{\rm dR}(X/\mathbb C)$，$\mathrm{pr}_p:F^p H^{2p}\to \operatorname{gr}^p_F H^{2p}$，$P_X=R\Gamma(X,\Omega^\bullet_{X/k})$。则
$$
 \boxed{\quad
       (r_p)_p(\mathcal N_X)=
        \bigoplus_{p=0}^{\dim X}
                 \mathrm{pr}_p\big(I^{2p}_{p,\,2p+1}(X)\big).
        \quad}                                                     \tag{1}
$$
左侧是一个整群的实际像，右侧一般只有 $k$ 线性，尚未取复张成。W1380 也把右侧每一份写为
$$
              \mathrm{pr}_p\big(F^p H^{2p}\cap\ker\nabla_{\mathbb C/k}\big).
$$
因此只用同一张椭圆曲线、同一处长度二捏点及其同一个 $K_0$ 核，即可对全部 $X,p$ 作 W1381 的来源检验。W1385 在复数底负循环全零时可取全部 $V^p$，这里加强了零条件，所得正好降到水平来源。

## 一　用周期读出给定整类

取 $x\in\mathcal N_X$，任选相对 $K_0$ 提升。按 [XVII 第二节](./silent-XVII.zh.md)相同的 CHSW 论证，令下标 $\mathrm{rel}$ 表示从 $X\times T$ 到 $X\times E$ 的同伦纤维，有
$$
                K_0^{\rm rel}\simeq HN_0^{\rm rel}
                      \xleftarrow{\sim} HC_{-1}^{\rm rel}.            \tag{2}
$$
此处循环均在 $\mathbb Q$ 底，亦可改为 $k$。虽 $E$ 不是射影直线，(2) 仍成立，因为抽象吹起中 $2o$ 及其约化点之间只相差幂零增厚。$K^{\rm inf}$ 和 $HP$ 的下降都适用。我们不要求整提升唯一，主册 W1382 已确保读数独立。

令 $z$ 为所取提升在 $HC_{-1}^{\rm rel}$ 的像，$z_T$ 为它忘掉相对结构后的类。由 $\operatorname{ch}^-(x)=0$ 及周期三角，存在
$$
             \beta_T\in HP_1(X\times T/k),\qquad
                            \beta_T\longmapsto z_T.
$$
记 $\beta_E=\rho^*\beta_T$。因为 $z_T$ 限到 $E$ 为零，$\beta_E$ 在 $HC_{-1}(X\times E/k)$ 中的像为零。反过来，**任一**满足后一个条件的 $\beta_E$ 都可使用。先按 $HP$ 的上述下降唯一取 $\beta_T$，再取其在 $HC_{-1}$ 下的像，因在 $X\times E$ 上为零，可以提到相对 $HC_{-1}$。按 (2) 得到相对整类。忘到 $X\times T$ 的整类即在 $\mathcal N_X$ 内，绝对有理数底负循环的整个零条件由同一条周期三角保证。

## 二　只在光滑的 $X\times E$ 上作绝对分解

在 $HP_1$ 中取权 $p+1$，映入 $HC_{-1}$ 的权 $p$。在 $X\times E$ 上此箭头为
$$
  H^{2p+1}(P_X\otimes_k P_E)\longrightarrow
  H^{2p+1}((P_X\otimes_k P_E)/F^{p+1}),\qquad
              P_E=R\Gamma(E,\Omega^\bullet_{E/k}).                  \tag{3}
$$
张量积用累加过滤。这里没有对奇异的 $T$ 断言交换无限和与完成。$X/k$ 在仿射图上为光滑代数的滤过余极限，微分形式的混合复形比较可由光滑 HKR 取滤过余极限。单权的周期为完成 de Rham，见 [Bals，定理 1.2、3.2](https://arxiv.org/pdf/2301.03112#page=2)。在本页光滑侧，普通微分只占非负次数，故该权在给定总次只涉及有限列。直接在混合复形模型中按形式次数和周期变量分组，固定权的正负循环比较就是 (3) 的蠢截断。沿有限仿射覆盖作 Čech 总复形即可。每个单权同时有投影和插入，不依赖其它权的个数。

由 $E/k$ 的 Hodge 退化，取一组适配滤过的上同调基，每枚以其所在滤过层的闭余圈表示。用这些代表映入 $P_E$，既是拟同构又在每份分次上为拟同构。这样可以先将 $P_E$ 换成这些带滤过的基直和，微分为零。给 $H^1_{\rm dR}(E/k)$ 取基 $\omega,\xi$，其中 $\xi$ 映为 $H^1(\mathcal O_E)$ 的基。在 $\beta_E$ 的权 $p+1$ 中取椭圆次数一的项，写成
$$
             c\otimes\omega+c'\otimes\xi,\qquad
                       c,c'\in H^{2p}(P_X).
$$
因 (3) 下为零，而两枚基的滤过级依次是一、零，必有
$$
 \begin{aligned}
      c &\in \operatorname{im}\big[ H^{2p}(F^pP_X)\to H^{2p}(P_X)\big],\\
      c'&\in \operatorname{im}\big[ H^{2p}(F^{p+1}P_X)\to H^{2p}(P_X)\big].
 \end{aligned}                                                       \tag{4}
$$
未用 $P_X$ 本身退化。反之只给一枚满足第一行的 $c$，令 $\beta_E$ 只含 $c\otimes\omega$ 这一项，就已满足第一节的条件。

## 三　相对读数正是第一枚系数

用下标 $\mathbb C$ 表示从 $P_X$ 投向复数底微分后得到的向量。任取 $(p,p)$ 对偶泛函 $\nu$，按 W1382 在复数底上收缩 $X$ 方向。相对 $z$ 的收缩取普通循环权零，落在
$$
            HC_{-1}^{(0)}(T,E;\mathbb C)
                \hookrightarrow HC_{-1}^{(0)}(T/\mathbb C)
                    =H^1(T,\mathcal O_T).
$$
这里单射由零次结构层上同调满射给出。其像是 $U(T,E)$，且按定义此收缩为 $\nu(r_p(x))\eta$。因此可以直接在忘掉相对结构的 $z_T$ 上计算。

收缩与周期三角和 $\rho^*$ 相容。于是先在 $\beta_E$ 换到复数底，收缩并取周期权一，再沿 $HP_1^{(1)}(T/\mathbb C)\cong HP_1^{(1)}(E/\mathbb C)$ 逆回，投向 $H^1(T,\mathcal O_T)$ 即可。换底、收缩都保持相应权分量，收缩产生固定的权位移 $-p$，只用到第二节的两项。因为 $c'_\mathbb C\in F^{p+1}$，它被收缩消去。$c_\mathbb C\in F^p$，故剩下
$$
                      \nu(\mathrm{pr}_p(c_\mathbb C))\,\omega.
$$
由 W1385 第一节的局部原函数计算，$\omega$ 在 $T$ 的结构层一次中给 $\eta$。所以
$$
                       r_p(x)=\mathrm{pr}_p(c_\mathbb C).           \tag{5}
$$
若连接约定相反，统一改一次符号即可。对 $P_X$ 而言 $F^{2p+2}$ 只从总次 $2p+2$ 开始，故 $H^{2p}(F^pP_X)$ 与 $H^{2p}(F^pP_X/F^{2p+2})$ 相同。结合 (4)，得 (1) 所需包含。反向每一项可用第二节最后的 $\beta_E$ 及第一节的整提升实现，只用了指定的一权，故其余 $r_j$ 同时为零。有限次相加即得整个 (1)。

## 四　量词边界

给定任意贝蒂有理 $(p,p)$ 类 $e$，主册 W1381 的代数数来源条件等价于
$$
                \mathrm{pr}_p(e)\in
                   \operatorname{span}_{\mathbb C}r_p(\mathcal N_X).
$$
这里的曲线一次选好，绝对核与目标的余维无关。在 $\mathcal N_X$ 中，每个输出都有全部权的绝对消失，但仍能以保留半正规化的整消失读回。此式没有保证每个有理霍奇方向均通过，也没有从代数数模型自动取得代数实现。
