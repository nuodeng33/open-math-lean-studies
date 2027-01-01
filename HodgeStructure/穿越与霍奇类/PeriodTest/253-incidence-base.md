# 253　若参数底上的某份交上同调本身已有支撑，可一并删除对应的纤维方向

工作手证。沿 [252](./252-incidence-supported.md)，$\mathbb V_0=\mathbb W^\perp$ 是扣除全部一般纤维几何余级一以后的正交补。再取任一有理偏极子变分（相对于带权重的 $Q$，限制非退化）
$$
                    \mathbb M\subset\mathbb V_0 .
$$
假设
$$
            IH^k(B,\mathbb M)=N^1 IH^k(B,\mathbb M).                     \tag{1}
$$
此处右侧指在某稠密开部限制为零的类。所有群都在有限型复代数簇上取，稠密开部须为 Zariski 开部。有限维性使 (1) 等价于对一份固定真闭集 $S\subset B$，全部这些类在 $B\setminus S$ 的限制为零。

则 [251](./251-incidence-flag.md) 的数 $2g$ 或 $r$ 还可以降到
$$
                  \operatorname{rk}\mathbb V_0-\operatorname{rk}\mathbb M .
$$
在 252 的指定支撑外，只需加一份 $e'((f')^{-1}(S\cap T))$。这里 $T$ 为一般的 $k$ 维很丰沛完全交，$f':Y'\to B$ 是分量解消的总族，$e':Y'\to X$ 是原簇映射。因为 $Y'$ 每一分量都支配 $B$，$(f')^{-1}S$ 维数至多 $a+m-1$。与 $a-k$ 份一般底超平面依次相交，每次要么至少降一维，要么已为空，故这份支撑的维数至多 $n-1$。

## 一　为什么带支撑的测试足够

写 $K=Rf'_*\mathbb Q_{Y'}$，采用从零次起的 $I(\mathbb M)$。由分解定理给出一枚
$$
          \iota:I(\mathbb M)[-m]\to K
$$
在 $U$ 的第 $m$ 级就是指定的包含。$Y'$ 上用带各分量重数的相对 Poincaré 对偶，它的伴随给一枚
$$
                     \iota^\dagger:K\to I(\mathbb M)[-m]
$$
在 $U$ 的第 $m$ 级是正交投影。这里 $DK=K[2a+2m]$，而 $D(I(\mathbb M)[-m])=I(\mathbb M)[2a+m]$，故上述两箭头确为同一次，配对符号约定在光滑开部校准。用 [252 第二节](./252-incidence-supported.md) 的普通截断论证，
$$
              \iota^\dagger(e'^*\alpha)
                         =\operatorname{pr}_{\mathbb M}\bar t_\alpha .
$$
取 $\gamma\in IH^k(B,\mathbb M)$。$\iota\gamma\in H^n(Y')$ 在 $(f')^{-1}(B\setminus S)$ 上为零，因为导出态射可作开限制。于是
$$
    \left(\operatorname{pr}_{\mathbb M}\bar t_\alpha,\,
                           H^{a-k}\gamma\right)_{IH}
       =\pm\sum_{Y'_i}d_i\int_{Y'_i} e'^*\alpha\cdot
                           \iota\gamma\cdot (f')^*H^{a-k}=0 .            \tag{2}
$$
$H$ 取构造 $T$ 的很丰沛类。第一步为伴随恒等式，第二步因后两项的乘积支撑在 $(f')^{-1}(S\cap T)$，而 $\alpha$ 在其像上限制为零。此处可像 [247](./247-height-cut.md) 一样使用相对杯积。

由可偏极交复形的硬 Lefschetz 与交上同调对偶，(2) 给出 $\operatorname{pr}_{\mathbb M}\bar t_\alpha=0$。也可直接看 $I(\mathbb M)[a]$ 是几何来源半单反常层的直和项，应用[分解及硬 Lefschetz 定理](https://arxiv.org/pdf/0712.0349#page=13)于 $B$ 到一点，直和上的 Lefschetz 同构按直和项分开。留在普通层中的该投影因而在交上同调中消失，回到 252 最后一节即可。

## 二　直接可用的情形

* 若 $H^k(B)=N^1H^k(B)$，所有在 $U$ 逐点固定的局部系统部分均可删除。固定部分由固定部定理给子变分，交上同调就是 $H^k(B)$ 与一份常系数的张量。例若 $B$ 是光滑射影有理簇，则正次数全部满足。可由有理参数的图在稠密开部为同构及仿射空间无正次上同调直接看出。
* 若有一张光滑射影、支配且一般有限的 $B'\to B$，使一份有限单值子变分拉回后为常值，且 $H^k(B')=N^1H^k(B')$，则该份也可删。直接在 $B'$ 上重新施行 251–252 即可，原关联族平坦换底，$l^s$ 的拉回按一般有限映射推拉仍非零。无需声称任意有限覆盖均保持原底的上同调条件。
* 若 $B=C\times\mathbf P^d$，$\dim C<k$，$\mathbb M$ 是某份 $C$ 开部上局部系统的拉回，且取其交复形，则 (1) 成立。按外积公式，含正次射影空间因子的各项均有支撑；唯一可能余下的 $IH^k(C,-)$ 因 $k>\dim C$，由交上同调硬 Lefschetz 也是一份正幂超平面倍数。此例要求 $C$ 光滑射影，相应局部系统可偏极。
