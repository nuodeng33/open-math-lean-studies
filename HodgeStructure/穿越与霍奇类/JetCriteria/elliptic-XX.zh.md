# 椭圆辅助曲线（二十）让代数关系直接依赖群坐标，达到联合超越度的幂次

**工作手证，待复核。** 沿 W1421。现在取
$$
     K=\mathbb C(\gamma_z),\qquad
     w=\operatorname{trdeg}_K K(z),\qquad D_w=g+1-w .
$$
因此 $1\le w\le v\le u\le a$。对任一固定形式弧，有
$$
       \boxed{\quad k=\dim Z<D_w\quad\Longrightarrow\quad
                   \mu(Z)\ll_z (\deg_L Z)^{D_w/(D_w-k)}.\quad}        \tag{1}
$$
这里 $Z\subset G$ 不可约约化，$G=\prod_{i=1}^r E_i^a$，$g=ra$，$z$ 的 $a$ 个坐标在有理数上线性无关。这正是主册该页第二节末尾较强的阈值。对于每组 $r,a,w,v,u$，次幂都可以在同一条弧上对所有 $k$ 同时达到，见 [XXI](./elliptic-XXI.zh.md)。

与 [XVIII](./elliptic-XVIII.zh.md) 相比，代价在于常数这次也可以依赖弧在某一枚**固定**判别式上的接触阶。以下给出只用有限精度的版本，不需要先把整条弧作代数化。

## 一　带精度的命题

给定 $0\le b\le a$，记 $D_b=g+1-b$。记 $x(t)$ 为 $\gamma_z$ 在 $G^\circ$ 中的仿射坐标，$\tau(t)\in t\mathbb C[[t]]^b$ 为任意 $b$ 个辅助级数。取多项式
$$
      \Phi(x,y,\theta),\qquad
      R_\nu(x,y,\theta)\quad(1\le\nu\le a),\qquad Q(x,y)
$$
总次数至多 $A$，$\Phi$ 在 $\theta$ 上首一，次数 $l\ge1$。设
$$
         \delta=\operatorname{ord}_t
                  (Q\operatorname{disc}_\theta\Phi)(x(t),\tau(t))
                 <\infty
$$
且有根 $\theta(t)\in\mathbb C[[t]]$ 满足
$$
  \Phi(x(t),\tau(t),\theta(t))=0,\qquad
  R_\nu(x(t),\tau(t),\theta(t))/Q(x(t),\tau(t))
                       \equiv z_\nu(t)\pmod {t^m}.
$$
设 $1\le m\le\mu(Z)$ 且 $k<D_b$。则
$$
            \boxed{\quad
                 m\le C_{G,L,A}(e+\delta)
                             (\deg_L Z)^{D_b/(D_b-k)}.
                       \quad}                                      \tag{2}
$$
特别不要求分母在起点非零，不要求超曲面 $\Phi=0$ 在这些点光滑。只需要指定的根，其余根不必在 $\mathbb C[[t]]$ 中。若 $b=0$，则 $k\le g$，包括 $Z=G$。

## 二　允许起点落在判别式上

应用 XVIII 的证明，把 $v$ 改成 $b$，$D_*$ 改成 $D_b$，$y(t)$ 改成 $\tau(t)$。写
$$
                 y_i=s_i^d-1,\qquad
                 s_{\xi,i}(t)=\xi_i(1+\tau_i(t))^{1/d}.
$$
保留那一页的 $P,\Gamma_\xi,V,m_\xi(V),N(V),M(V)$。需要验证 XVIII 式 (3) 的首项改为 $C_0(e+\delta)N(V)$ 后仍然成立。对 $\dim V=0$ 原来的论证不变。以下设 $0<\dim V<g+1$。若每枚 $m_\xi(V)\le\delta$，直接成立。否则 $Q\operatorname{disc}\Phi$ 在 $V$ 上不恒为零。因为代入每条提升弧得完全相同的原级数，阶为 $\delta$。

在 $V$ 的仿射坐标环上就地把首一式 $\Phi$ 分裂成按顺序编号的 $l$ 份根。其分裂代数是自由秩 $l!$，可逐次添加一枚根并用首一除法除去相应的一次因子。它是约化环，因为泛点上判别式非零，原来的自由模嵌入泛点上的标量扩张。即使闭纤维中有重根，仍然可以用这份环判定某个多项式是否为零。

在第 $h$ 根上，以
$$
     \widetilde\eta^{(h)}_{i\nu}=
       Q^2\Phi_\theta(x,y,\theta_h)
               \left(\omega_{i\nu}-d(R_\nu/Q)(x,y,\theta_h)\right)
$$
表示清分母后的形式。此处 $\Phi_\theta$ 一律在 $(x,y,\theta_h)$ 取值。先把
$d\theta_h=-d_{x,y}\Phi/\Phi_\theta$ 代入，再乘出分母，故每份形式都有环境仿射坐标的多项式表达式。$x,s$ 次数为 $O_A(d)$，各根次数为 $O_A(1)$。

在一般点上清分母因子可逆，照 [XIX](./elliptic-XIX.zh.md) 第一节，各根仍分别有一枚有理依赖行。因为若无，则同样的向量场给出群坐标与代数函数 $R_\nu/Q$ 的一条实际叶弧，平移后其联合超越度至少 $g+1$，与维数矛盾。这里 $R_\nu$ 和 $Q$ 可依赖任意群坐标。

用上述多项式代表照 XIX 第二节取各自秩，作各项 $P_\rho$ 并按全部秩排列求和。这次没有单位分母须清，所得 $F$ 仍是原底环境多项式，属于余法微分最高子式理想，在 $V$ 上不恒为零，次数至多常数乘所给余法方程的次数预算（预算至少为 $d$）。

## 三　为什么不必把喷射提升至正规化

XIX 式 (4) 的张量（使用已经清分母的形式）在分裂代数上**严格为零**，因在所有泛点都为零，而原代数嵌到泛点。固定一条 $\Gamma_\xi$。在 $\mathbb C((t))$ 的有限扩张内分裂 $\Phi(x(t),\tau(t),\theta)$，把给定的 $\theta(t)$ 排在第一位。根都是整元，乘加不损失阶数。仍令 $\operatorname{ord}_t t=1$。模掉 $t^{m_\xi(V)}$，这就定义从分裂代数到扩张赋值环相应商的映射，因为 $V$ 的所有方程到该阶都为零，且编号根满足完整的首一分解。

以弧速度收缩该张量。只有第一根会用到求导。第一根上的所有 $\widetilde\eta^{(1)}$ 沿弧至少消失 $m-1$ 阶，因给定根上 $R_\nu/Q$ 与 $z_\nu$ 符合至模 $t^m$，而清分母不会降低阶数。故如 XIX 第三节同样得到
$$
                 m_\xi(V)\le le+(l+1)
                                       \operatorname{ord}_t F(\Gamma_\xi).
$$
这里 $m_\xi(V)\le m$，没有把其它根上的误差假设为零。由此接回 XVIII 第三节即证 (2)。

## 四　固定形式弧的推论

在 $z$ 的坐标中取 $K$ 上的超越基 $\tau$，于是 $b=w$。扩张 $K(z)/K(\tau)$ 为有限可分。取一枚原始元，把最小多项式的系数都写成 $x,\tau$ 的有理函数。原始元再乘以这些分母的共同倍数，可使多项式首一且系数变为多项式。具体地，首一次数 $l$ 的式子中第 $i$ 个低阶系数乘该共同倍数的 $i$ 次幂。于是新根在 $\mathbb C((t))$ 内整于 $\mathbb C[[t]]$，必属于 $\mathbb C[[t]]$。平凡扩张可用 $\Phi=\theta$。

各 $z_\nu$ 在根的幂基中展开，清分母后给出所需 $R_\nu,Q$，其中 $Q(x(t),\tau(t))\ne0$。判别式的值也非零，故 $A,\delta$ 都是仅依赖该弧的有限常数。式 (2) 对任意 $m\le\mu(Z)$ 使用这份完全相同的数据，得 (1)。把目标先乘固定非零整数 $q$，乘法同态有限，所以 $w$ 不变。

本结论依赖 W1421 第二节的形式微分论证与 XVIII、XIX 中的几何估计，均为手证。它没有假定给定的事先未知函数是微分方程的解。
