# L19d：连续低指中段长行，伸缩势和双倾斜的配对

**定理。** 取 [R12](R12-long-row-compact.md) 的 $3\le q\le4$，$d=2/q,\ m=2+d,\ \kappa=2m,\ n=2-d,\ r=t^2$。长行在第一谱点的权为 $1-w$，短行的权为 $w$。置
$$
 0<w\le1/2,\qquad
 a=(5+3t)/10,\qquad b=[t^2+w(1-w)(1-t^2)^2]/a=uv/a .
$$
下表按行分别使用所列的 $c$：

| 域 | $t$ | $w$ | $c$ |
| --- | --- | --- | --- |
| D0 | $[19/100,2/5]$ | $[6t^m/5,3/10]$ | $41/50$ |
| D1 | $[7/40,2/5]$ | $[3/10,1/2]$ | $23/25$ |

在 D0 或 D1 上存在长行可用变分 $f$ 满足
$$
      p_r>r p_1,\qquad q_f>0,\qquad \Pi_{f,b}(x)\ge0\quad(x\ge0).    \tag{1}
$$
故对 $3<q\le4$，这些域内的严格三射线下界最坏点均可排除，因短行由 [L19c](L19c-affine-low-shift.md) 在 $a$ 处满足同一接口，依 [L18 §3](L18-paired-lower.md) 配对再用 [L19 (4)](L19-two-channel-support.md)。经典推导及有舍入误差外包的 [C++ 证书](check_l19d.cpp)，未 Lean。

## 1. 选择的势和用于比较的函数

照 R12 §1 选 $y=ct$，令 $T=t^\kappa$，
$$
  L^\kappa=\frac{T(1-c^\kappa)+w(1-T)}
                 {1-c^\kappa+w c^\kappa(1-T)},\qquad
  \rho=\frac{(c^{-2d}-c^4)(1-y^\kappa)}
              {(1-L^\kappa)(1-(t/L)^\kappa)} .
$$
真实伸缩变分取 R12 的归一
$$
 F=\phi_L+\rho(t/L)^4\phi_y,\qquad
 \phi_i(x)=\frac{x^m-i^{2d}x^2}{x^m-i^{2m}} .
$$
R12 在其表格用 $4/5$，但以上恒等式和 R12 §§2–3 的单点下界对任意 $0<c<1$ 均适用。特别 $(1-T)(1-c^\kappa)>0$，$L^\kappa-T$ 的分子为 $w(1-T)(1-c^\kappa T)$，$1-L^\kappa$ 的分子为 $(1-w)(1-T)(1-c^\kappa)$，故 $0<y<t<L<1$。

令 $h=1-A$，$A=2-C^2-C,\ C=2\cos(\pi/m)$。取 [L19c §1](L19c-affine-low-shift.md) 的 $\beta,c_i,b_i$，明确区分该稿的双倾斜函数和 R12 原来的互补压缩：
$$
 \mathcal Z(z^2)=4z^3\left(\beta+
             \sum_{i=1}^2 c_i\frac{b_i}{z+b_i}\right),\qquad
 f_0=F+(7/25)\mathcal Z .
$$
这里 $z=\sqrt x$。只给 $f_0$ 验证 (1) 的后两式；实际使用的变分是
$$
          f=F+\frac7{25}\frac{q_{\mathcal Z}}{q_{x^n}}\,x^n .
$$
这是两种可用变分的正组合，$p_r>rp_1$ 由 L19a §1。由 L19c (4) 得 $q_f=q_{f_0}$，$\Pi_{f,b}\ge\Pi_{f_0,b}$。该比较与所选 F 极点、移位 $b$ 无关。

## 2. 新增项在各切点的精确余式

沿用 R12 (2)，令 $\ell=t$ 或 $1$，$v=z/\ell$，列出 $H=\varphi(\ell^2)/\ell^2$、$D=\varphi'(\ell^2)/H$ 与
$$
  \frac{\varphi(\ell^2 v^2)/\ell^2-H-HD(v^2-1)}{(v-1)^2}=H\,P(v)/Q(v).
$$
若某系数为零则整项及其贡献取零，$D$ 依公式沿用，无需求比值。

* $\varphi(z^2)=4\beta z^3$ 时 $H=4\beta\ell,\ D=3/2,\ P(v)=1/2+v,\ Q=1$。
* $\varphi(z^2)=4c_i b_i z^3/(z+b_i)$ 时写 $\xi=b_i/[2(\ell+b_i)]$，则
$$
 H=\frac{4c_i b_i\ell}{\ell+b_i},\qquad D=1+\xi,\quad
 P(v)=\xi b_i+b_i(1/2+\xi)v,\qquad Q(v)=b_i+\ell v .
$$
确实将 $(\ell+b_i)v^3-(D v^2+1-D)(b_i+\ell v)$ 除以 $(v-1)^2$ 即得 $P$。因此新增的两种余式都是**恒等式**，只有 F 的两极需用 R12 §2 的 Stieltjes 切线下界。所有分母正；两侧分别用正确的 $H,HD$ 取值和导数，绝不以某一侧的下界替换另一侧的锚值。

## 3. 重放与范围

将 R12 的 [check_r12.cpp](check_r12.cpp)（SHA-256：<code>3d8da39e2f8e1139822e92dce8e69fc7bfcddb0711dc6cfb98c14a1ac87ce7bd</code>）置于同一目录，按 [check_l19d.cpp](check_l19d.cpp) 文件头指令编译运行，须保留断言和 R12 §4（含 [π 入口澄清](R12-erratum.md)）的 IEEE-754 binary64、最近舍入及禁 FMA 等约束。原驱动改名后不被调用；可能出现其非 void 函数无显式 return 的编译警告。本次验收只运行新驱动。

* 每域从单位三维闭盒仿射映至 $t,w,d$。D0 仅在 $w-(6/5)t^m$ 的外包上界严格为负时剪枝。未剪掉的分支先验证 $q_{f_0}$ 严格正，再按 R12 (3) 分低、高两段；取 $z_\mathrm{cut}=3L/5$，低段用反序平移 $t/z_\mathrm{cut}$，高段用正序平移 $z_\mathrm{cut}$，故没有未覆盖谱段。
* 代码只复用 R12 的有理余式、<code>Cell::Fpart</code>、<code>val::shiftq</code>、<code>check</code> 及其外包算术，不使用原来的纯 Z 或跨零组合测试。新增关于 $h$ 的多项式、两项简单分母、移位和比例全部经同一 jet 加乘除处理。每个 F 项的分母和余式分子次数不超过四，新增 $\mathcal Z$ 的分母次数至多二、余式分子至多三，故最终通分后次数至多十四，在数组和二项式精确整数范围内。断言检验最近舍入，且结束时无上下溢、非法运算或除零。
* D0：剪枝 12,455 叶，验收 577,466 叶，最大深度 27，节点 1,179,841。D1：不剪枝，验收 3,487,481 叶，最大深度 24，节点 6,974,961。这里的叶是覆盖连续参数的闭盒，非抽样；重放须两个 PASS 均成立。

由 [L19b](L19b-long-outer.md) 覆盖 $t\ge2/5$ 或 $w\le(6/5)t^m$，R12 的 R0、R1 覆盖 $7/320\le t\le7/40$ 及 $7/40\le t\le19/100,\ w\le3/10$ 中剩余部分，D0、D1 即补齐中段；不需要依赖 R2、R3。**本拼接只到 $t\ge7/320$ 的三射线，以及小权外域**；更短谱与两列入口仍须另证。
