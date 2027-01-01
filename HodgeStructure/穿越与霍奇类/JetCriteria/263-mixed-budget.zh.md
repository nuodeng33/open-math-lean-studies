# 混合复形的有限方块及尖点中指定读数需要几条来源

接 [253](./253-mixed-match.zh.md) 和 [262](./262-dual-square.zh.md)。保持 253 的混合复形 $C,E$、空间 $L$、映射 $\pi$，$V=H_0(C)$。置 $U_0=0$。将待实现的张量写作
$$
                  T\in V\otimes L
                       \ \longleftrightarrow\ R:L^\vee\to V .
$$
注意 [262](./262-dual-square.zh.md) 的输入空间在这里是 **$L^\vee$**。取 $N\ge1$ 使 $P_{N+1}=0$。所需存在性已在 253 第三节给出。

## 1. 有限方块直接取自任一完整闭链

将 $\pi$ 延成一条 $f:E_1\to L$，仍在 $b_E E_2$ 上为零。两对向量空间都以 $0,\ldots,N$ 为下标。取
$$
 \begin{aligned}
   \mathcal E&=\bigoplus_i E_{1+2i}^\vee,\qquad
   &\mathcal F&=\bigoplus_i E_{2i}^\vee,\\
   \mathcal X&=\bigoplus_j C_{1-2j},&
   \mathcal Y&=\bigoplus_j C_{-2j}.
 \end{aligned}
$$
所有越界分量均取零。第一对用 $\iota=f^\vee$ 放在 $i=0$，以及
$$
   (\partial a)_i=a_i b_E+a_{i+1}B_E .
$$
第二对用
$$
   (d x)_j=b_C x_j+B_C x_{j+1}.
$$
取 $\mathcal Y_0$ 为只在首格非零的 $b_C$ 闭向量，$q:\mathcal Y\to V$ 在此取同调类，别处任选线性延拓。$\mathcal F_s,\mathcal X_s$ 分别只留 $i,j\le s$。则 262 的两条过滤恰为
$$
      A_s=(P_{s+1})^\perp,\qquad B_s=U_{\min(s,N)} .
                                                                    \tag{1}
$$
确实 $\partial\mathcal F_s$ 在奇次槽上正是消灭 $b_E y_i+B_E y_{i-1}=0$（$0\le i\le\min(s,N)$）全部解的泛函。右式由 $d x\in\mathcal Y_0$ 逐项可见。首格 $b_C x_0$ 对同调无贡献，其余部分从 $x_s$ 到 $x_1$ 正是 253 末段所用的链。特别 $B_0=0$。

设有一份完整负循环一次闭链 $Z=\sum v^e Z_e$，输出为 $T$。由下列两组张量按第二槽配对成矩阵
$$
  M_{ji}=(Z_{i-j})_{(-2j,1+2i)},\qquad
  N_{ji}=-(Z_{i-j})_{(1-2j,2i)}.
$$
此处第二枚字母只在带指标时表示矩阵。$i<j$ 时全取零，故第二组矩阵保持指定的过滤。在 $-2j,2i$ 双次数的 $v^{i-j}$ 列读闭链方程，正得 $dN=M\partial$。的确 $E$ 的两份微分从偶数次的 $C$ 槽过来，所以没有额外负号。$j=N$ 时未列的 $j+1$ 块必为零，而 $i=0$ 时缺少的 $E_{-1}$ 槽本来就是零。投到 $M\iota$ 只剩 $00$ 格，因 $f b_E=0$，$Z_0$ 的闭性给其在 $\mathcal Y_0$ 内。读同调恰为 $qM\iota=R$。

反过来，若有这样一份线性方块，则 262 给出 261 的允许项。等级 $s$ 的每一项是
$$
                  u\otimes p,\qquad u\in U_s,\quad p\in P_s,
$$
因为 $L$ 有限维。按 253 第一节，取 $DX=0,\ DA=v^s X,\ DY=v^sY'$，用
$$
                         X\otimes Y-A\otimes Y'
$$
得到一条真实闭链，其读数就是该项。相加即得所需输出。这里只承诺读数一致，没有要求补出的方块等于任何最初给出的方块。

## 2. 条数的准确答案

把上式称为一份等级 $s$ 的来源。不对任意闭链先收取这份费用，问题是用这一形式实现同一读数最少需要几份。设第 $s$ 级最多 $m_s$ 份。则答案由 261 直接给出。对每个 $0\le l\le r\le N$，给定 $T$ 经自然投影
$$
           V\otimes L \longrightarrow
                         (V/U_l)\otimes(L/P_{r+1})
$$
后，所得矩阵秩必须至多为 $\sum_{l<s\le r}m_s$。**这些限制同时也是充分的**。可行时只需恰好 $\operatorname{rank}T$ 份。若先已给出任意完整闭链，可不设分级上界，将该输出直接压缩到它自己的秩。

应用到 [254](./254-cusp-filter.zh.md) 的稳定读数，可用 $N=\lfloor(\dim X+1)/2\rfloor$。这次未必有 $P_{N+1}^\infty=0$，故先要求 $T\in U_N\otimes L$，并把最后一个 $A_N$ 直接设为 $L^\vee$。也即对 $r<N$ 用 $P_{r+1}^\infty$，对 $r=N$ 投影时第二槽全部保留。因为原级别超过 $N$ 时 $U_s$ 已经停止增长且 $P_s^\infty$ 只能缩小，这样恰好检验只允许 $1,\ldots,N$ 的稳定来源。$N=0$ 时只有零读数。这里一个稳定来源是 $U_s\otimes P_s^\infty$ 的可分解向量。对每个有限曲线截断可各自选择相应的链，按 254 的整体证明所得总像成立，未假定各层已经选到相容链。

Lean 的 [GateProof](./GateProof/AUDIT.txt) 覆盖 261 的带预算算法和 262 的方块定理。此页从混合复形到有限线性数据的取值及反向构造仍为手证。上述计数也不等于产生一枚代数循环在几何上需要的最小次数。
