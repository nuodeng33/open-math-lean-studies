# L19-final：两块行范数压缩下界 $3/2\le p\le8/5$

**定理。** 任取正整数 $m_1,m_2,N,d_1,\ldots,d_N$ 及相容实或复矩形块 $T_{ij}\in\mathbb C^{m_i\times d_j}$。记
$$
 \|T\|_p=(\operatorname{tr}|T|^p)^{1/p},\qquad
 C_p(T)=(\|T_{ij}\|_p)_{1\le i\le2,\ 1\le j\le N}.
$$
则
$$
             \boxed{\quad \|T\|_p\ \ge\ \|C_p(T)\|_p,\qquad
                        3/2\le p\le8/5 .\quad}
$$
零槽、总秩亏和列宽不等均允许。以下是经典证明链的入口，含外部比较及有限算术证书。它不以单点的未知宽度邻域拼凑连续区间，亦不主张整个 MI-01、Lean 核验或优先权。

## 1. 两列取对偶，三列保留原符号

只证 $3/2<p\le8/5$，固定每个有限输入令 $p\downarrow3/2$，各块范数、压缩表及总范数连续。置
$$
 s=p/2,\quad q=p/(2-p)\in(3,4],\quad K=q-1,\qquad
 p'=p/(p-1)=2q/K\in[8/3,3).
$$
$q$ 是曲率指数，不是共轭指数 $p'$。

若有严格违例，固定其两个输出维数 $m_1,m_2$，允许全部有限块列数及相容有限宽度。如 [L01 §2](L01-positive-signed-span.md) 取正则参数零，在此环境中选全局极小
$$
 \lambda=\min_{T\ne0}\frac{\operatorname{tr} Q^s}{\operatorname{tr}S^s}<1,
 \qquad Q=TT^*,\quad C=C_p(T),\quad S=CC^\top,\quad \operatorname{tr}S^s=1 .
$$
具体地，删零列，若实列外积 $c_j c_j^\top$ 线性相关，可在保持 $S$ 的非负权重线段上重配（列乘权重平方根）。由迹幂凹性选不增端点消列，直至外积独立，故至多三列。每列按左 Gram 平方根可重建为宽 $m_1+m_2$，归一后取极小是紧问题。消列后仍是同一全局极小值，而非预先限定宽度的受限极值。由正半定矩阵的反三角不等式排除 $S$ 秩一或 $S_{12}=0$，故 $S\succ0,\ S_{12}>0$，非零列数必为二或三。

两列时令 $J=S^{s-1}C$。若有一槽 $J_{ij}\le0$，则至多一列两项同时严格正。由 [D01 固定来源与审计](D01-davis-source-audit.md) 所列 Davis 团队的 [Opposite 定理](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d8784064866316540d42d7ca482fd7b85b/results/audenaert-norm-compression/opposite.md) 直接矛盾；条件不是说另一列逐项非正。否则 $J$ 全正，所有原槽非零，因 $S^{s-1}$ 的非对角元负。[L03 §§1–2](L03-dual-transfer.md) 的同形 Hölder 和 Euler 等式给出 $D=Q^{s-1}T$（负幂在核上置零），
$$
 C_{p'}(D)=\lambda J,\qquad
 \max_{X\ne0}\frac{\|X\|_{p'}}{\|C_{p'}(X)\|_{p'}}
       =\frac{\|D\|_{p'}}{\|C_{p'}(D)\|_{p'}}=\lambda^{-1/p}>1
$$
在相同两输出维数、全部有限列数与相容宽度下成立。这违反 [U62](U62-upper-eight-thirds-to-three.md) 的 $[8/3,3]$ 上界；此处其实只需严格违例，不需把 $D$ 的全局性传给更大环境。

## 2. 三独立外积的相反比较

写
$$
 \gamma=\lambda^{1/s},\quad W=(Q/\gamma)^{1/(q+1)},\quad H=S^{1/(q+1)},
 \qquad \mathcal W(R)=\|P R^{q/2}(I-P)\|_2^2
$$
其中 $P$ 表示任一块行投影或相应的标量坐标投影。由 [L05 (7)–(8)](L05-three-ray-lower-bound.md) 的带符号列接触和三射线曲率，$\mathcal C(W)>\mathcal C(H)$ 而 $\mathcal D_q(W)\le\mathcal D_q(H)$。在总支撑内取逆，零原块用单侧变分；伸缩轨道秩固定。这里不限制梯度符号。由 [L19 (4)](L19-two-channel-support.md) 在 $3<q\le4$ 取 $a=q/2$ 得
$$
                         \mathcal W(W)<\mathcal W(H).                \tag{1}
$$

改将 $W,H$ 同除以原 $H$ 的最大特征值；(1) 不变。令
$$
 Y=W^{q/2},\quad Y_0=H^{q/2},\quad\operatorname{spec}(Y_0)=\{1,t^2\},
 \quad r=t^2,\quad d=2/q,\quad m=2+d,\quad n=2-d .
$$
有 $0<t<1$。换行令短行在 $1$ 的谱权为 $0<w\le1/2$，长行为 $1-w$。相应均值 $u=w+(1-w)r,\ v=1+r-u$，故 $uv=r+w(1-w)(1-r)^2$。由真实行伸缩的全局最优性及一阶导，
$$
 \operatorname{tr}(D_\rho Y^m D_\rho)^s\ge
 \operatorname{tr}(D_\rho Y_0^m D_\rho)^s,\quad
 D_\rho=\sqrt{\rho}\,P+I-P,\quad \rho>0,\qquad
 \operatorname{tr}P Y^2=\operatorname{tr}P Y_0^2 .
$$
由 [L17a (1)](L17a-dual-moment-large-spectrum.md) 亦有两行各自的 $\|P W^K P\|_{q/K}<(H^K)_{ii}$。

因 $ms=2$，按 [L18b §2](L18b-lower-open-window.md) 得到 [L18 (3)](L18-paired-lower.md) 的凸势，即在每行 $PYP$ 的正交谱基上，势值之和不超过标量参考值，谱自变量二次齐次。可用变分包括有限行伸缩 F、互补压缩 Z、本行压缩 $x^n$ 及它们的非负组合。此处只用 L18b §2 的代数恒等式和势的构造（对任意所给指数，$0<s<1,\ 1<q/K<2$）；不引用该稿的邻域宽度或小谱阈值。

按 [L18 §3](L18-paired-lower.md) 的行配对与其中 (7) 的记号，只需以下任一证书即可推出 $\mathcal W(W)\ge\mathcal W(H)$：

* 两行移位 $a,b>0,\ ab\le uv$，各有可用变分 $f$ 使 $f'(r)>r f'(1)$、$q_f>0,\ \Pi_{f,a}(x)\ge0$ 对所有 $x\ge0$（长行以 $b$ 代 $a$）；
* 某行同样成立但 $q_f=0$，此时 $\Pi$ 与移位无关，单行即可。

## 3. 无缝覆盖

以下各域取同一项内给定的配对，不跨项混合。设 $w_0=(6/5)t^m$。

1. 若 $t\ge2/5$ 或 $w\le w_0$，用 [L19a](L19a-uniform-low-row.md) 的短行 $a=5/8$ 和 [L19b](L19b-long-outer.md) 的长行 $b=8uv/5$。
2. 余下 $0<t<2/5,\ w>w_0$。当 $7/320\le t\le7/40$，或 $7/40\le t\le19/100,\ w\le3/10$ 时，仍取 $a=5/8$ 与 $b=8uv/5$，长行分别按 [R12](R12-long-row-compact.md) 的 R0、R1（或单行零差商）。无需 R2、R3。
3. 当 $19/100\le t<2/5,\ w\le3/10$，或 $7/40\le t<2/5,\ w\ge3/10$，用 [L19c](L19c-affine-low-shift.md) 的短行 $a=(5+3t)/10$ 与 [L19d](L19d-middle-pair.md) 的长行 D0、D1，$b=uv/a$。
4. 当 $0<t<7/320,\ w>w_0$，置 $J=(w+(1-w)t^{2n})^{1/n}$。短行仍用 $a=5/8$，长行取 $b=8uv/5$ 或单行零差商。$J\ge t$ 由 [R12a](R12a-long-row-geometric.md)；$J\le t$ 由 [R12b](R12b-long-row-below.md) 取严格负的 $q_Z$ 和严格正的 $q_F$，以正权组合消去三阶差商。$J=t$ 两证均适用。

各接缝都至少落在一组完整证书内。故 $\mathcal W(W)\ge\mathcal W(H)$，矛盾，完成证明。

## 4. 可复核范围

下界新增参数证书在本目录，以启用断言的 Python 3（SymPy、NumPy）和 C++17 分别运行：

```
set -eu
python3 -BI check_l19a.py
python3 -BI check_l19b.py
python3 -BI check_l19c.py
D=$(mktemp -d)
for src in check_r12.cpp check_r12a.cpp check_r12b.cpp check_l19d.cpp; do
  g++ -std=c++17 -O3 -frounding-math -ffp-contract=off "$src" -o "$D/run"
  "$D/run"
done
```

后三份 C++ 源码共享同目录的 check_r12.cpp，分别独立编译，不串接主函数。使用 [R12 §4](R12-long-row-compact.md) 及 [π 澄清](R12-erratum.md) 的 IEEE-754 binary64 最近舍入、显式余量外包契约；禁用 fast-math、收缩融合和关闭断言的选项。R12a 取低段 $y^2N$ 的更正版（3974、352 叶），R12b 五组依次 32543、226、22475、9904、9 叶。各程序只验所列标量域，不验整个极值论证。上界所需的独立证书及依赖按 U62 重放，外部结果的具体版本与量词见 D01。
