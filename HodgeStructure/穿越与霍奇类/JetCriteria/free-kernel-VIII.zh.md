# 去掉零系数八　多一行后允许所有余维，先算两次投影留下的普通项

固定 [第六份](./free-kernel-VI.zh.md) 的原簇、$L$、$B$、$N$，现在取 $m\ge N+1$ 枚一般行。记 $Y_m=W^m$、$U_m,V_m,H_m,\Delta_m$ 等沿[第一份](./free-kernel-I.zh.md)定义，射影位置为 $\mathbf P^N,\mathbf P^{m-1}$，两枚超面类分别记 $x,c$。底点在 $S$ 上的超面类仍记 $h=c_1(L^2)$。以下 $R$ 可为任意光滑连通复拟射影簇，群均取有理系数，记
$$
           A^a(Z)=\mathrm{CH}^a(Z\times R)_{\mathbf Q},
               \qquad E_m=\prod_{i=1}^m\eta_i.
$$
负余维群为零。每张箭头都在 $R$ 上取恒等，标记 $e_m$ 为全体反号。将再用同一套图给全部最低权的同构，包括奇次。写 $\delta_m=m-d-1$。

## 一　目标与中间对应

对所有整数 $p$，有
$$
  \mathcal L_m:A^p(S)\xrightarrow{\sim}
                           e_m A^{N-d+p}(U_m).                         \tag{1}
$$
理由是 $\Delta_m=S$，因为主册 1774 的前 $N$ 行已在 $S$ 上生成理想，余下的有限点再用一行避开。去逐行不动点和每行 Chow 同构如第五份，对任意目标维数适用。$\mathcal L_m$ 仍取核线解消图上固定第一位置、放开第二位置的正向箭头。各 $m$ 行及单删一行时的光滑性仍由第一份证明，主册 1775 对每批选定行的秩计算不变。

在 $H_m$ 中记
$$
  T_U=j_{U*}q_U^*,\quad Q_U=q_{U*}j_U^*,\qquad
  T_V=j_{V*}q_V^*,\quad Q_V=q_{V*}j_V^* .
$$
两张特殊项分别对应 $U_m\times\mathbf P^{m-1}$ 和 $V_m\times\mathbf P^N$。按第五份的 Cayley 公式，直接有
$$
                   Q_U T_U=(-1)^{m-1},\qquad Q_V T_V=(-1)^N .
$$
定义
$$
  M_m=Q_V T_U\mathcal L_m:A^p(S)\to e_m A^{p+\delta_m}(V_m),\qquad
  C_m=Q_U T_V:e_m A^{p+\delta_m}(V_m)\to e_m A^{N-d+p}(U_m).
$$
$M_m$ 沿用主册 1790 的未加号方向。

## 二　一个复合恒为单位，另一侧容许普通项

有
$$
                C_m M_m=(-1)^{N+m-1}\mathcal L_m .                    \tag{2}
$$
将 $T_U\mathcal L_m\alpha$ 先沿 $V_m$ 分解，其特殊项为 $(-1)^NT_V M_m\alpha$，普通项均为
$$
     E_m x^i c^j\gamma,\qquad i\le N-1,\quad j\le m-1,\qquad
                        \gamma\in\mathrm{CH}^*(R) .
$$
施 $Q_U$ 后，仅 $j=m-1$ 可能留下 $E_m x^i\gamma$。但 $E_m|_{U_m}$ 在未附乘前已为零。事实上 $\operatorname{codim} E_m=m$，用 (1) 时对应 $\mathrm{CH}^{d+m-N}(S)=0$。故普通项全消，得到 (2)。这里不能只靠两张普通基的指数重合。

反向对 $\beta\in e_m A^{p+\delta_m}(V_m)$，先沿 $U_m$ 分解 $T_V\beta$，再用 $Q_V$。普通项此时以 $x^i c^j$ 中 $i=N,\ 0\le j\le m-2$ 为限。故
$$
 e_m A^{p+\delta_m}(V_m)=
  M_m A^p(S)+
       \sum_{j=0}^{m-2} E_m c^j\,\mathrm{CH}^{p-d-1-j}(R).
                                                                         \tag{3}
$$
不主张末尾这些生成元彼此独立。在 $V_m^\circ$ 上，$c$ 由任一非零坐标平凡化。余下唯一可能的普通项来自 $E_m$。这个项也可由某一个坐标面推前，见下一份。

## 三　全次数的同调解释

暂取 $R$ 为点。上述 (1)–(3) 也对普通有理上同调成立，按次数把 $H^k(S)$ 对应到
$$
         e_m H^{k+2(N-d)}(U_m),\qquad
         e_m H^{k+2\delta_m}(V_m) .
$$
Tate 扭随位移，不再写出。第一箭头的逐茎、边界及积分左逆如第二份第一节，此时 $\Delta_m=S$ 无任何附加项，适用于所有 $k$。其余计算同样只用推拉和普通基。由 (3) 每个 $e_m H^b(V_m)$ 均纯重 $b$，因为被同重的纯结构满射覆盖。这一步不对非射影 $V_m$ 的其它符号作纯性假设。
