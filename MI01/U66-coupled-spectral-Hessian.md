# U66：左右投影的混合 Hessian 与对称两列排除

**结论。** 设 $4<q\le8,\ K=q-1,\ p=2q/K$。在 [G04](G04-global-extremal-pencils.md) 的严格全局上界极值中，两输出维数上限相同、允许任意有限列数和相容宽度。若极值有两列实现，且行列独立重排后 $V=C_p(T)$ 是实对称正定二阶阵，则矛盾。这里是对**严格最坏点**的排除，不是对任意给定有对称压缩表的输入取局部极值；亦未排除不等角两列或一般三列。经典证明，未 Lean。

## 1. 两个投影和共同谱变量

如 [U61 §4](U61-large-row-mismatch.md)，只用 $p>2$ 的 [U03](U03-square-output-reduction.md) 将这样的实现压到四块同阶方阵，保持 $V$ 与全局最大比值，故共轭转置仍为同一环境的全局极值。严格违例有 $S=VV^\top\succ0,\ S_{12}>0$；本结论的 $V$ 四格皆正。令
$$
 s=q/K,\quad \gamma=\|TT^*\|_s/\|S\|_s>1,\quad
 X=T/\sqrt\gamma,\qquad A=(XX^*)^{1/K},\qquad H=S^{1/K}.
$$
任意整体正尺度均可。取左极分解 $X=A^{K/2}U$，部分等距延拓为酉矩阵。$P$ 为第一个输出行投影，$P'$ 为第一个输入列投影，$R=UP'U^*$。标量端对 $V=H^{K/2}U_0$ 定义 $P_0,R_0$ 同理；本定理下 $U_0=I,\ R_0=P_0$。

在 $A$ 的正交谱基（谱值 $x_i\ge0$）上记
$$
 [f;M,N]_A=\sum_{i,j}\frac{x_i^q+x_j^q}{2}
     f(v_{ij})\operatorname{Re}\overline{M_{ij}}N_{ij},\qquad
 v_{ij}=\tfrac12|\log(x_i/x_j)|.
$$
双零项删去，单零取 $v=\infty$，以下函数均连续延至两端。记 $[f;M]=[f;M,M]$，常数函数一记 $1$。在无歧义时省下标。$\Delta$ 记矩阵端减去对应标量端。定义
$$
 e(v)=\frac{\cosh v}{\cosh(qv)},\quad
 j(v)=\frac{K\sinh v}{\sinh(Kv)\cosh(qv)},\quad
 J(v)=j(v)\cosh(Kv),\quad
 C(v)=1-\frac{\cosh((K-1)v)}{\cosh(qv)},\quad
 W(v)=1-\frac1{\cosh(qv)}.
$$
前三个函数在 $0$ 为一，在 $\infty$ 为零，后两者反之。

**接触与二阶条件。** 即使 $P_0\ne R_0$，仍有
$$
 \Delta [1;P]=\Delta [1;R]=\Delta[e;P,R]=0,                           \tag{1}
$$
$$
 \Delta\{[1-j;P]+[1-j;R]+2[e-J;P,R]\}\ge0.                            \tag{2}
$$
证明：对 $X$ 及 $V$ 同时作左右乘 $(I+aP)^{1/2},(I+bP')^{1/2}$，$a,b$ 为零附近实数。由全局性，实表端的 Schatten $p$ 次幂减矩阵端的相应量非负，在零点取等。两一阶导分别为 $s[1;P],s[1;R]$，因为是投影。再对单个格子作 $X+\epsilon P X P'$ 的伸缩；以 $V$ 作标量端仍在零点取等。一阶导除 $2s$ 后为
$$
 \operatorname{Re}\operatorname{tr}P A^{K/2} R A^{1+K/2}
      =[e;P,R],
$$
即得 (1)。这些变分不要求左右共同对角化。

对两参数伸缩，两个纯二阶导除以 $s/K$ 后恰为 $[j;P]$ 和 $[j;R]$，混合二阶导同除后为 $[K e+J;P,R]$。事实上左纯导取 $A^{K/2}(I+aP)A^{K/2}$ 的迹幂，右纯导用伴随；混合导先取左导 $s\operatorname{tr}P(A^{K/2}(I+bR)A^{K/2})^s$ 再对 $b$ 求导。对谱对 $x,y>0$，三者在只除 $s$ 时的纯、混合系数依次为
$$
 (xy)^K\frac{x-y}{x^K-y^K},\qquad
 (xy)^{K/2}\frac{x^q-y^q}{x^K-y^K}.
$$
用 $\sinh(qv)=\sinh(Kv)\cosh v+\cosh(Kv)\sinh v$ 即得。合流按导数取值；单零系数均为零，可直接在固定支撑上微分。沿 $a=b$ 的二阶符号结合 (1) 给 (2)。

另有
$$
 \Delta[C;P]>0,\quad \Delta[C;R]>0,\qquad
 \Delta[W;P]\ge0,\quad \Delta[W;R]\ge0 .                            \tag{3}
$$
确实 $[C;P]=\mathcal W_1(A)$，$[W;P]=\mathcal W_{q/2}(A)$，$R$ 对应转置端同量。前两式由 [U05](U05-cross-gap.md) 的严格交叉比较，后两式由 [U63](U63-cancelled-mass-half-power.md) 对左右实际行伸缩分别应用。这里 $\mathcal W_b(A)=\operatorname{tr}P A^b(I-P)A^{q-b}$。

## 2. 一个全轴双向支撑

固定 $K>2,\ v_*>0$。存在常数 $a,b>0,\ L=a+b+1$，使对一切 $0\le v\le\infty$，实对称阵
$$
 \begin{pmatrix}
 L-a W-C-b(1-j)&-L e-b(e-J)\\
 -L e-b(e-J)&L-a W-C-b(1-j)
 \end{pmatrix}\succeq0 .                                           \tag{4}
$$
在 $0,v_*$ 对向量 $(1,1)$ 取等。所有函数在本节按 $q=K+1$ 定义。

写 $k=K/2$。对正有限 $v$，将两个特征值分别乘以 $\cosh(qv)$ 得
$$
 \begin{aligned}
 G_+(v)&=a+\cosh((K-1)v)-(L+b)\cosh v+bK\sinh v\coth(kv),\\
 G_-(v)&=a+\cosh((K-1)v)+(L+b)\cosh v-bK\sinh v\tanh(kv).
 \end{aligned}
$$
令
$$
 R_D(v)=\frac{\cosh((K-1)v)-\cosh v}{\cosh v-1},\qquad
 R_B(v)=\frac{K\sinh v\coth(kv)-2\cosh v}{\cosh v-1}.
$$
前者严格正且导数正：加一后是 $\sinh((K-1)v/2)/\sinh(v/2)$ 的平方，用 $x\coth x$ 严增。后者导数严格负，极限依次为 $(K^2-4)/3$ 和 $K-2$，故为正。为验证导数，若 $R_B'(\xi)=0,\ \xi>0$，把
$$
 2\sinh(kv)(\cosh v-1)(R_B(v)-R_B(\xi))
$$
展开，仅含 $k+1,k,k-1$ 三个不同正频率的双曲正弦，在零点至少三重，$\pm\xi$ 各至少二重。但非零六项实指数和最多五个实零点，按重数计（除去最小指数再求导，逐次 Rolle 即得）。由两端不同，不能恒零。因此
$$
 b=-R_D'(v_*)/R_B'(v_*)>0,\qquad a=R_D(v_*)+bR_B(v_*)>0
$$
恰使 $G_+$ 在 $v_*$ 双切零。

现在展开
$$
 \begin{split}
 2\sinh(kv)G_+
   ={}&\sinh((3k-1)v)+(bK-L-b)\sinh((k+1)v)\\
     &+2a\sinh(kv)-(1+L+b+bK)\sinh((k-1)v).
 \end{split}                                                       \tag{5}
$$
首项频率最高。八项实指数和的七个实零点已被 $0,\pm v_*$ 穷尽，故 $G_+$ 在正轴上除 $v_*$ 外严格正；$v_*$ 恰二重。并且 $bK-L-b<0$：若非负，(5) 除以 $\sinh((k-1)v)$ 后在 $v>0$ 严增，不可能有双零。而
$$
 \begin{split}
 2\cosh(kv)G_-
   ={}&\cosh((3k-1)v)+(L+b-bK)\cosh((k+1)v)\\
     &+2a\cosh(kv)+(1+L+b+bK)\cosh((k-1)v)>0 .
 \end{split}
$$
因此 (4) 正确，端点按连续性；在 $0$ 处为对角 $L$、非对角 $-L$，在 $\infty$ 处全零。

## 3. 与极值的严格冲突

取 $v_*=\frac12\log(\lambda_{\max}(H)/\lambda_{\min}(H))>0$。以 (4) 作用于每个 $(P_{ij},R_{ij})$，乘谱权再求和，得
$$
 \begin{aligned}
 0\le{}&
 L([1;P]+[1;R]-2[e;P,R])
      -a([W;P]+[W;R])-([C;P]+[C;R])\\
 &\qquad -b([1-j;P]+[1-j;R]+2[e-J;P,R]).
 \end{aligned}                                                      \tag{6}
$$
标量端 $P_0=R_0$ 且只用频率 $0,v_*$，故右端恰为零。矩阵端减去标量端后，由 (1)、(2)、(3) 却严格负。矛盾。

本证明只用整体极值在左右伸缩与单格伸缩上的一阶、二阶必要条件，加上 U05 和 U63。一般不等角两列虽然也满足 (1)–(3)，但此时 (4) 在标量端未必给出零余量；不能直接把 (6) 的严格比较当作原题矛盾。
