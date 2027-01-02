# 移动曲线十四　临界指数与可直接放弃的代数子集

沿[第十份](./moving-curve-X.zh.md)。取 $2\le p<n$，$0\ne\alpha\in H^{2p}(X,\mathbf Q)$ 有理霍奇。仍取同一张只参数化整曲线的开部 $U_{\rm par}$。给定任一固定代数闭集 $Z\subset X$，允许为空。

**工作手证。** 若 $\operatorname{codim} Z\ge\max(3,p)$，则 $\alpha$ 代数，充要为有一列第十份 (1) 的标记映射 $\phi_i$，在每个紧集 $K\subset X-Z$ 上满足
$$
       \sup_i\|F_{\phi_i}^\circ\|_{L^n(K)}<\infty,\qquad
               \|(F_{\phi_i}^\circ)^{0,2}\|_{L^1(K)}\to0.                \tag{1}
$$
以 $\int_K |d\phi_i|\,|\bar\partial\phi_i|\to0$ 替换第二项也等价。有 $\|d\phi_k\|_\infty=O(\sqrt k)$ 时，只须将第七份的 $\|\bar\partial\phi_k\|_\infty=O(k^{-1/2})$ 改善到 $X-Z$ 上的局部 $L^1$ 小阶。

## 一　局部条件足以给全局代数来源

必要性由第十份的全纯嵌入。对充分性，记 $V_i=\phi_i^*Q$。沿子列把第一陈类模秩固定，再如第十份用线丛扭转，令各份行列式拓扑相同。选一枚同一拓扑行列式上的全纯结构及 Hermitian 度量，用其 Chern 联络调每一份扭后丛上的迹。

于是无迹部分不变，全曲率在 $X-Z$ 满足[第十二份 (1)](./moving-curve-XII.zh.md)。由[第十三份](./moving-curve-XIII.zh.md)得到 $X$ 上的代数反身层 $\mathcal V$，使某个子列尾部上有
$$
                  \zeta_p(V_i)|_{X-Z}=\zeta_p(\mathcal V)|_{X-Z}.
$$
这里取了 $p<n$，且 $\zeta_p$ 正好不变于上述扭转。因 $X$ 光滑，右边来自 $X$ 上一份实际代数类。由标记定义，$\alpha$ 在 $X-Z$ 上也等于 $X$ 上某个有理代数类的限制。两者在 $X$ 上的差从 $H^{2p}_Z(X)$ 来。由支撑对偶它来自 $H_{2n-2p}(Z)$，故当 $\operatorname{codim} Z\ge p$ 时必为余维 $p$ 分量的基本类的有理组合，得到结论。

## 二　不要求 $p$ 的分界

若只假设 $\operatorname{codim} Z\ge3$，同一证明仍给出
$$
           \alpha\in A^{2p}(X)+
               \ker\big(H^{2p}(X)\to H^{2p}(X-Z)\big).                 \tag{2}
$$
若较小余维的通常有理霍奇猜想已知，则此时也推出 $\alpha$ 代数。确实 (2) 的带支撑部分仍为有理霍奇类。取各 $Z_j$ 的光滑射影解消 $\widetilde Z_j$，上面所用的同调像由
$$
               \bigoplus_j H_{2n-2p}(\widetilde Z_j)
                         \longrightarrow H_{2n-2p}(X)
$$
给尽。理由是到纯目标的像已由紧源同调的最小权给出，而适当满射从光滑射影解消给满该权。可对偶地用 Deligne 的最高权拉回单射。再用纯可极化霍奇结构取有理霍奇提升，按各分量的对偶换成余维 $p-\operatorname{codim} Z_j<p$ 的类，即可用归纳并实际推前。

以上将严格小量的控制集中到去掉任一固定余维三闭集后的开部。没有从 (2) 推到在仿射开部上随意选取全纯结构即可，也没有假设任一假想异常集都能落进这样一个代数闭集。
