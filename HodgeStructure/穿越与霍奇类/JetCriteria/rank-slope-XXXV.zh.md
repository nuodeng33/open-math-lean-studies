# 可缩仿射底上的驻定曲线，连非有理的复泛函也能检验

**工作引理。** $X$ 光滑连通复射影，$1\le p\le\dim X$。取任意复线性泛函
$$
    \lambda:H^p(X,\Omega_X^p)\to\mathbb C,\qquad
                     \lambda(A^p(X)_\mathbb C)=0 .
$$
设 $T$ 是有限型约化复仿射概形，$H^2(T^{\mathrm{an}},\mathbb C)=0$。取 $X\times T$ 上实际丛 $\mathcal F$。令 $c:\mathbb A^1_s\to T$ 是一条代数曲线，其在 $D_0=(s^2=0)$ 的限制为常值。记 $\mathcal F_s$ 为拉回丛，$\mathcal F_0$ 为零点限制。在 $D_0$ 以严格常值作识别。

若 $c$ 提至半正规化 $T^{\rm sn}$ 后在 $D_0$ 仍为常值，则对 $\mathcal F_s$ 于 $\mathbf P^1$ 的任一完美延拓都有
$$
               \Theta(\overline{\mathcal F},\mathcal F_0,
                                            \mathrm{id}_{D_0})=0.   \tag{1}
$$
用 normal/general/170 的相对读数记号。这里不要求 $\lambda$ 来自有理数。特别适用于任何正权仿射锥，无需假设它有光滑射影有理紧化。

## 一　在紧化上保持原来的丛族

取充分高 $X$ 向扭转，使相对零次直像为丛并生成，因 $T$ 仿射可用有限多个全局截面生成。得射影 Quot 上的一份态射。在 $T$ 的任一射影紧化与此 Quot 的乘积里取图的约化闭包，再作半正规化，得适当半正规射影簇 $R$。
其开部正是 $T^{\rm sn}$，因半正规化与开限制相容。普遍商限制给 $\mathcal G$ 于 $X\times R$，沿 $R$ 平坦，在开部为原丛的拉回。$X$ 光滑，故这是完美对象，可从局部自由逐核消解与纤维的有限投射维数推出。

令 $U=T^{\rm sn}$。有限半正规化在复点上为同胚，故 $H^2(U,\mathbb C)=0$。$\mathbb A^1$ 半正规，故 $c$ 唯一提升到 $U$，再延为 $\mathbf P^1\to R$。最后的延拓由适当性和直线正规性得到，未要求原来的 $T$ 自己完备。假定 $c$ 在 $U$ 上仍驻定，使此延拓给出 (1) 所需的严格常值识别。

## 二　复泛函下的周期类也为零

如 normal/general/136、142，将 $\lambda$ 用闭调和 $(\dim X-p,\dim X-p)$ 形式表示。取
$$
     \mu=(\lambda\otimes1)
       \operatorname{ch}_{p+1}(\mathcal G)^{2p,2}
                       \in H^2(R,\mathbb C),
$$
上标为两因子的拓扑 Künneth 次数，$\lambda$ 在其余 Hodge 型上取零。$\mathcal G$ 完美，陈特征是普通贝蒂陈特征。

对 $R$ 的各不可约分量作光滑射影解消 $Y\to R$。$\mu_Y$ 在 $U$ 的逆像上为零，因 $H^2(U)=0$。所以 $\mu_Y$ 在余集支撑，在光滑 $Y$ 上是有限份边界素除子类的复线性组合。可由删去余维至少二的部分后用普通纯性直接得到。又对 $Y$ 的任一曲线，取其正规化 $C$，则
$$
        \int_C\mu_Y=
           \lambda\!\left((\operatorname{pr}_X)_*
                 \operatorname{ch}_{p+1}(\mathcal G|_{X\times C})\right)=0 .
$$
曲线次数在复化的除子类空间上给出分离检验，故 $\mu_Y=0$。这里是 $H^2(U)=0$ 先给出了除子张成，不能仅由 $\lambda$ 是复泛函推出这一点。

按 [Deligne 第三篇的真超覆盖权谱序列](https://www.numdam.org/item/PMIHES_1974__44__5_0/)，$H^2(R)$ 向这些光滑模型拉回的核在 $W_1$ 内。另一方面，**完整的** $2p,2$ 拓扑分量给出有理纯 Hodge 结构
$$
           H^{2p}(X,\mathbb Q)^\vee(-p-1)\longrightarrow H^2(R,\mathbb Q)
$$
的态射。左侧权二。因陈特征与 Künneth 保持混合 Hodge 结构，该像由严格性与 $W_1$ 交零。$\mu$ 在这一有理像的复化内，所以 $\mu=0$。这里没有把 $\lambda$ 本身说成有理态射。

## 三　普通微分及相对读数

按 normal/general/136 以 $\lambda$ 作混合复形收缩，次一权周期像就是上述 $\mu$。由完备 de Rham 的
$\widehat{\rm dR}^{\ge1}\to\widehat{\rm dR}\to\mathcal O$
三角，普通一次读数在 $dH^1(R,\mathcal O_R)$ 内。半正规射影概形上 $H^1(R^{\rm an},\mathbb C)\to H^1(R,\mathcal O_R)$ 满，故此读数为零。详细比较同 normal/general/142 第二节，那里贝蒂有理性只用在周期像消失一处，此处已独立证明。

用 $\mathbf P^1\to R$ 及一点到 $R$ 的箭头，在 $D_0$ 上严格相合，故普通一次读数按相对纤维的自然性仍为零。无穷处改变完美延拓无影响，因按局部化差只来自 $X\times\{\infty\}$ 上的项，且 $\lambda$ 消去这些代数类。于是 (1) 成立。

若只在 $s=0$ 附近给这个同一条曲线、其余点另有延拓，只要已给出的代数态射定义于直线的非空开邻域，同一证明也成立。此时最后一步用有限多个补点。关键条件是 $T$ 本身的二次上同调消失，仅有曲线邻域的解析可缩性并不足够。

## 四　加强为仿射锥顶的任意代数开邻域

上面 $H^2(T^{\rm an},\mathbb C)=0$ 的条件可替换为下述条件。
$T$ 为一张可缩代数锥 $Y$ 在顶点的某个仿射开邻域。换言之，有态射
$$
       \rho:\mathbb A^1\times Y\to Y,\qquad
         \rho(0,y)=o,\quad \rho(1,y)=y,\quad o\in T .
$$
不要求 $\rho$ 保持这份开部。

仍按第一节作紧化，取第二节的任一光滑射影解消，现记 $Z\to R$。令 $U_Z$ 为半正规开部 $T^{\rm sn}$ 的逆像。其上有态射 $h:U_Z\to T$。在 $U_Z\times\mathbb A^1$ 的开部 $\rho(u,h(z))\in T$ 上拉回 $X\times T$ 的原丛。此开部包含 $U_Z\times\{0,1\}$。丛可作相干延拓于 $X\times U_Z\times\mathbb A^1$，因环境光滑即完美。比较 $u=0$ 和 $u=1$ 的普通拓扑陈特征，两份完全相同，因为两次限制同伦。前一份从 $X$ 拉回，后一份即原丛在 $X\times U_Z$ 的限制，故 $\mu_Z|_{U_Z}=0$。第二节余下论证逐字成立。

这使本引理能用于一份仅在锥顶邻域为丛的构造。无需在所有喷射上预先排除跳秩，也无需假定任意 Zariski 小开集的二次上同调为零。
