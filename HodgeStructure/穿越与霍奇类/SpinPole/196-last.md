# 196　保留最后一枚零权，门槛仍能严格提高一次

在[195](./195-twenty.md)的同一族中有加强
$$
             \boxed{\quad\max_{B\to Y}\operatorname{ord}_B(t)
                             \ \ge\ \min(21,M).\quad}              \tag{1}
$$
第 195 份消去的是整份复形的延拓障碍。这里仅需消掉这份障碍在真实局部上同调中的像。为此要把自然映射写成链映射，不能只说源和靶看起来有不同次数。

## 一　自然映射具体经过哪一项

仍在[194](./194-complex.md)的标架丛上工作，写 $\mathcal F=\Omega_{\widehat X}^{c-1}$。完全交余维 c，所以
$$
      \mathbf R\underline\Gamma_{\widehat W}\mathcal F[c]
                 \simeq \mathcal H^c_{\widehat W}(\mathcal F)[0] .
$$
低于 c 由正则列消失，高于 c 因只有 c 枚方程。将第 194 份的映射接上忘掉支撑的自然映射，得
$$
        \mathcal C_r\longrightarrow
         \mathbf R\underline\Gamma_{\widehat W}\mathcal F[c]
                       \longrightarrow\mathcal F[c].              \tag{2}
$$
我们声称复合可取为一条只读 $a=c,\ s=0,\ \nu=0$ 位置的实际链映射。

取整数 $N\ge r$。用 $u_i^N$ 的 Koszul 消解，非正次数，第 $-a$ 项以大小 a 的集合 A 编号，先张 $\mathcal F$。这是支撑复形的一份有限模型，送入 Čech 局部上同调的零次公式为
$$
                v\longmapsto [v/\prod_i u_i^N] .
$$
固定全体变量的顺序后，忘支撑到 $\mathcal F[c]$ 即投到最左项 $-c$，差一个统一号。可对每个单变量核对。$[\,\mathcal O\xrightarrow{u_i^N}\mathcal O\,]$ 放在 $-1,0$ 次，分别用恒等与除以 $u_i^N$ 两个映射送入移位后的局部化复形。再把各个单变量映射张起来即可。令此有限模型的 A 基权为 $-N(c-|A|)$，则各映射权零。

明确给出从 $\mathcal C_r$ 到该有限模型的映射。若 $s>0$ 送零。若 $s=0$，先把第 194 份 (2) 最后一项中的 $e_i$ 换作 $du_i$，得到 $\mathcal F$ 的一份系数。将第一方向上的 $T_\nu e_A$ 送到
$$
      \begin{cases}
       e_A\displaystyle\prod_{i\notin A}u_i^{N-1-\nu_i},
                               &\nu_i=0\text{ 对所有 }i\in A,\\
       0,&\text{其它情形}.
      \end{cases}                                                \tag{3}
$$

对第一方向微分，删去 $i\in A$ 时，若 $\nu_i=0$ 则多出 $u_i u_i^{N-1}=u_i^N$，若 $\nu_i>0$ 则
$u_i T_\nu$ 与 $T_{\nu-e_i}$ 代入后恰好相消。若 A 中其它下标仍为正，则两边都为零。第二方向的边界因 $du_i-e_i$ 变零而消失。因此 (3) 给出链映射。其零次送入 Čech 后恰为第 194 份的映射。最后投到 $-c$ 次，A 为全集，恰只留下声称的那些项。

## 二　只要求上方的障碍消失

假设 $r<c$ 且 $r<M$。取 $\mathcal C_r$ 的子复形，由 $a+s<c$ 的各项组成。微分使 $a+s$ 降一，所以确实为子复形。商复形 $\mathcal Q$ 的每一项满足 $a+s\ge c$，因而第 194 份 (3) 给
$$
                           l\le r-a-s<0 .
$$
按[195 第二节](./195-twenty.md)的同一计算，
$$
                      \mathbb H^1_{\widehat Z}
                              (\widehat X,\mathcal Q)_0=0.
$$
现在 (2) 作为链映射经过 $\mathcal Q$，因此在权零的支撑超上同调一次上为零。

对 (2) 作沿 $\widehat Z$ 的局部化。因 $\widehat Z\subset\widehat W$，有
$$
    \mathbf R\underline\Gamma_{\widehat Z}
               \mathbf R\underline\Gamma_{\widehat W}\mathcal F
                          \simeq
    \mathbf R\underline\Gamma_{\widehat Z}\mathcal F .
$$
故 $\widehat U$ 上原差 $\omega$ 在
$H^{c+1}_{\widehat Z}(\widehat X,\mathcal F)$
中的延拓边界，正是它在 $\mathcal C_r$ 上的边界经 (2) 所得的像。由上段这个像为零，所以原差确实能延到 $\widehat W$ 上。再由第 192 份第三节得矛盾，证明加强。

这里没有让 $\mathbb H^1_{\widehat Z}(\widehat X,\mathcal C_r)_0$ 整体消失。$a+s=c-1$ 处可能出现零扭转，所幸整个这个位置已被必经的链映射舍去。
