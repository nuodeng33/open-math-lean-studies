# 椭圆辅助曲线（十八）提升同一条弧的基坐标，消去代数关系多付的次数

**工作手证，待复核。** 保留 [XVI](./elliptic-XVI.zh.md) 的设定。$z=(z_1,\ldots,z_a)$ 的 Zariski 闭包记为 $H\subset\mathbb A^a$，$v=\dim H$，$D_*=g+1-v$。对任意不可约约化闭子簇 $Z\subset G$，$k=\dim Z<D_*$，有
$$
      \boxed{\quad
             \mu(Z)\le C_{G,L,H}\,e\,
                      (\deg_L Z)^{D_* /(D_*-k)} .
                   \quad}                                           \tag{1}
$$
这里常数允许依赖 $H$。按 [XVII](./elliptic-XVII.zh.md)，对于每组 $r,a,u,v$，指数同时在所有 $1\le k<D_*$ 上达到。这给 W1421 下界 $g+1-v$ 以下的每个参数维数一份**最优幂次**，比 XVI 式 (4) 恰少了分子中的 $v$。关键是同一枚未知的闭子簇也要通过同一条弧的全部基坐标提升。下页处理有限 étale 中的相容性。

## 一　采用与次数预算相匹配的许多起点

取 $H$ 的射影闭包的一份光滑射影解消 $H'$，在其正则稠密开部为同构。形式弧的泛点在该开部，因为按定义它在 $H$ 中稠密。由适当性，$z(t)$ 提到 $H'$，记中心为 $o$。坐标函数 $T_\nu$ 在 $o$ 附近正则。

可取一份有限投影 $\pi:H'\to\mathbf P^v$，使在 $\pi(o)$ 的全部纤维点处都 étale，且各 $T_\nu$ 在这些点上都正则。具体在一份很丰沛嵌入里取过 $o$ 的 $v$ 枚一般超平面，交点横截且避开全部极点。再取一枚超平面避开有限交点，作投影分母。所得态射无基点且拉回 $\mathcal O(1)$ 丰沛，故有限，微分条件由横截得到。

取 $\pi(o)$ 为原点的仿射坐标 $y=(y_1,\ldots,y_v)$。缩小到一份主开集后，投影是固定有限 étale 覆盖，各 $T_\nu$ 均正则。还可将其写成一份首一多项式
$$
                         \Phi(y,\theta)=0
$$
且判别式为单位。只需在该纤维上选取互异常数值，延成仿射逆像上的一函数。它的前 $l=\deg\pi$ 次幂（从零次开始）在该纤维上构成基，缩小后即给单生成表示。

这批数据的次数和 $l$ 均可按 $H$ 一次有界。每个投影适用于原像开集内所有中心，而位于 $H$ 上方的开集拟紧，故只需有限份投影。把像点平移到零也不增加次数。

写 $y(t)$ 为提升弧的投影。对任意整数 $d\ge1$，采用
$$
               y_i=s_i^d-1,\qquad
               s_{\xi,i}(t)=\xi_i(1+y_i(t))^{1/d},
                      \qquad \xi\in\boldsymbol\mu_d^v .
$$
各根的常数项取 $\xi_i$。取 $G$ 在固定嵌入中过原点的仿射片 $G^\circ$，用通常仿射坐标嵌入
$G^\circ\times\mathbb A^v$ 并记其射影闭包为 $P$。得到 $d^v$ 条弧
$$
                    \Gamma_\xi=(\gamma_z,s_\xi)\quad\text{在 }P.
$$
对任一不可约约化闭子簇 $V\subset P$，令 $m_\xi(V)$ 是 $\Gamma_\xi$ 通过 $V$ 的长度与给定 $m$ 之小者，记
$$
                 M(V)=\sum_\xi m_\xi(V),\qquad
                 N(V)=\#\{\xi:m_\xi(V)>0\}.
$$

写 $j=\dim V,\ \Delta_V=\deg V$。则
$$
                             N(V)\le d^j\Delta_V .                   \tag{2}
$$
确实全部起点由一批次数至多 $d$ 的仿射方程给出，群位置固定，$s_i^d=1$。在 $V$ 内若有正维部分，逐次取一般线性组合使每个仿射正维分量维数下降。每一步的零维部分保留，Bézout 给 (2)。

## 二　同时控制全部起点的下降

设 $0<j<g+1$。假设 $V$ 的环境余法空间能由沿它消失的 $O(b)$ 次方程在一般点张满，其中 $b\ge d$。则存在 $j-1$ 维不可约闭子簇 $V_i\subset V$ 与正整数 $a_i$ 满足
$$
 \begin{split}
           \sum_i a_i\Delta_{V_i}&\le C_0 b\Delta_V,\\
                         M(V)&\le C_0 e N(V)+C_0\sum_i a_i M(V_i).
 \end{split}                                                         \tag{3}
$$
常数只用固定几何和上面的次数常数。若 $j=0$，直接有 $M(V)\le eN(V)$，因为第一组指数的最早非零阶至多为 $e$。

只须处理有起点的 $V$。按 [XIX](./elliptic-XIX.zh.md) 的有限覆盖引理，有一枚次数 $\le C b$ 的仿射多项式 $F$，在 $V$ 上非恒零，属于 $V$ 仿射坐标环对正规化的导子，同时对每一枚上述弧满足
$$
             m_\xi(V)\le C e+C\operatorname{ord}_t F(\Gamma_\xi).
                                                                    \tag{4}
$$
在正规化上取 $F$ 的零除子并推回，如 XIV 式 (5) 得 (3) 首式。对每个起点，若有某项 $m_\xi(V_i)=m$，第二式在这一起点上已够。否则各自取所有 $V_i$ 的最小阶方程，按重数相乘得 $P_\xi$。仍有 $P_\xi^2/F$ 在该仿射片的 $V$ 上正则。把它表示成环境多项式，沿这条弧取阶得
$$
         \min\{m_\xi(V),\operatorname{ord}_t F(\Gamma_\xi)\}
                                  \le2\sum_i a_i m_\xi(V_i).
$$
配合 (4) 后再按起点相加，得 (3)。这里各起点可以用不同的 $P_\xi$，但 $F$ 与除子必须共用。

## 三　按总接触选最大值

设 $1\le m\le\mu(Z)$，故 $Z$ 过原点。取
$$
  D'=g+1,\quad d=\left\lceil(\deg_L Z)^{1/(D_*-k)}\right\rceil,\quad
  B_j=Q^{D'-1-j},\quad A_0=1,\quad A_{j+1}=A_j dB_j\quad(0\le j<D').
$$
其中 $Q>1$ 是足够大的固定常数。目标取 $Z^\circ\times\mathbb A^v$ 在 $P$ 中的闭包 $U$。这是在 $Z$ 的齐次方程中添加 $v$ 枚自由坐标，故
$$
           \dim U=k+v<D',\qquad \Delta_U=\deg_L Z\le d^{D'-(k+v)},
                   \qquad M(U)=m d^v .
$$
照 XVI 选用使
$$
                R=\max_{V\subseteq P,\ j=\dim V<D'}
                                      \frac{M(V)}{\Delta_V A_j}
$$
达到最大值的不可约约化 $V$。因 $M(V)\le M(U)$，得 $\Delta_V A_j\le \Delta_U A_{k+v}\le A_{D'}$。又对包含 $V$ 的任何簇，总接触不会减少，照 XVI 第二节的相同推理，XV 给出沿 $V$ 消失且在一般点张满余法空间的次数 $O(b)$ 方程，$b=dB_j$。这里常数包括 $\deg P$，与 $d,Q$ 无关。

对 $j>0$，(2) 与 (3) 合给
$$
                M(V)\le C_0 e d^j\Delta_V+
                            C_0^2 R A_{j-1}d B_j\Delta_V
                    = C_0 e d^j\Delta_V+\frac{C_0^2}{Q}M(V).
$$
取 $Q>2C_0^2$，得 $R\le2C_0 e$。对 $j=0$ 已有此界。故
$$
                   m d^v\le 2C_0 e\Delta_U A_{k+v}
                            \le 2C_0 e A_{D'}\ll e d^{g+1}.
$$
消去 $d^v$ 即为 (1)。

如果实际读数先乘 [X](./elliptic-X.zh.md) 的固定 $q$，只需把 $H$ 换成其固定倍数，$e$ 与 $v$ 不变。故对任何维数 $\le k$ 的共同实现，响应像的最小次数仍至少是 $(m/e)^{(D_*-k)/D_*}$ 的固定正倍。对**每份**固定 $H$ 都有这个下界，上界取等指 XVII 为各 $r,a,u,v$ 构造出的例子，不断言一切具有这些数字的弧都取同一量级。
