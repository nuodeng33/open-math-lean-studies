# J05　A 图对 C 折点两侧的补偿：两个完整的半轴

## 结论和范围

首一中心化 \(Y=X^{32}+\sum_{i=0}^{30}Y_i X^i\)。记
\(B=(Y_9,\ldots,Y_{30}),\ \eta=Y_7\)。
取 J04 的同一中心
\[
\begin{split}
B_*={}&(239/6,-52982/3,300,-245767/42,-139,399,466,59,43,-54,-32,\\
      &\quad 11/2,-6,-75,-10,-52,-20,6,-10,18,-2,7),\\
\eta_*={}&-32231/42,\qquad u_*=Y_8^*=-2129035/336.
\end{split}
\]

**结论。** 存在 \(B_*\) 的一个开邻域 \(V\subset\mathbb R^{22}\)，对所有 \(B\in V\)，在
\[
                  \eta\ge -6200\qquad\text{或}\qquad
                  \eta\le -330000000                                           \tag{1}
\]
上，**任意** \(Y_8,Y_6,Y_5,Y_3\) 和 \(Y_4,Y_2,Y_1,Y_0\) 都给出 A 类真实六乘法输出在完整目标空间中的欧氏闭包点。在上游有向公式、有限正则图和原门读出守卫同时有效的一般位置，净无序有向数 \(I_A\ge2\)，故至少有 **4 个有序正则实 A 原像**。这是下界，不是精确原像数。第一段包含 J04 的折点上下两侧；缩小 J04 的开片，在其上也有 C 的真覆盖。因而仅凭该局部 C 图消失，不能在这里构造联合实像的开缺口。

(1) 的端点是保守的有理界，不是精确分界。未说两段之间存在缺口，未证明每个例外目标本身都有 A 真表示，亦未声称固定高标签不变的纤维内闭包或全局稠密性。

## 1. 引用的有向公式与独立于低槽的常数

本页使用研究仓库分支 `codex/mf25-four-report-synthesis` 固定提交 [ebd7f53，目录及总账本](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/README.md) 的计算机辅助经典结果。具体依赖为 [有向数与实际有序提升](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-horizontal-index.md)、[全图式 (3)](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-quadratic-line-ends.md)、[G 的有限边界](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-g-boundary.md)、[各有向项](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-index-zero.md)及[低槽公式](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-index-lines.md)。此处不把引用的无穷远分类算作新证明。

唯一写 \(Y=S^2+R\)，\(S\) 首一十六次，\(S_{15}=0,\deg R\le15\)。\(S\) 与 \(R_{9..15}\) 完全由 \(B\) 决定；其余 \(Y_i\) 与相应 \(R_i\) 只差 \(B\) 的函数。记
\[
 \tau=R_{15},\quad H=S_{13}S_{14}-4 S_{11}/3,\qquad
 f(w)=[v^9]\sqrt{v^{16}S(1/v)-w v^{16}R(1/v)/\tau}
\]
（平方根常数项为一）。上游公式在一般位置为
\[
\begin{split}
 I_A&=I_*+ Z_9, \qquad
 |Z_9|\le m:=\#\{w:f(w)=0,\ w/\tau>0\},\\
 2I_*&=21-\operatorname{sgn}R_{14}+2a_s-L_{51}-n+2\chi+J_5+J_6+2(2+J_*+J_{\rm cut}),\\
 a_s&=\operatorname{sgn}(-2f(0)\tau).
\end{split}                                                               \tag{2}
\]
此处 \(m\) 按不同实根计；一般位置各合格根恰贡献 \(+1\) 或 \(-1\)。本页不用猜测这些符号。

在 \(B_*\) 有 \(\tau=68853/1024>0,H=-3/2,S_{13}=-1,R_{14}<0\)。
有理 Sturm–Tarski 与 Cauchy 指数计算给
\[
 (a_s,L_{51},n,\chi,J_5,J_6,J_*,J_{\rm cut})=(1,5,6,0,-1,0,-2,0),
 \qquad I_*=6.                                                            \tag{3}
\]
关键是让 (3) 对**无界**的 \(\eta\) 也一致有效。上游的未特化多项式中，除 \(Z_9\) 及 \(f(0)\) 外，\(R_3,\dots,R_8\) 唯一的出现是 G 组第四行 \(K^2R_7\)；\(f(0)\) 本来只依赖 \(S\)。第四行只在 \(J_{\rm cut}\) 判号时可能用到。按 G 页 §1，先要 \(N(p)=0\)、\(K=-\tau p^3/B_6(p)>0\) 及第三行二次式的判别式 \(D_0(p)>0\)，其中 \(B_6=p^3 B_{\rm Laurent}\)。\(N,B_6,K,D_0\) 全都不依赖这六个低槽；后两者在 \(\mathbb Q[p]/(N)\) 中计算。九次 \(N\) 无重，\(N(0)\ne0\)，与 \(B_6,K,D_0\) 互素。记 \(\mathrm{TaQ}(u,N)=\sum_{N(p)=0,\ p\in\mathbb R}\operatorname{sgn}u(p)\)，则
\[
  \big(\mathrm{TaQ}(1,N),\mathrm{TaQ}(K,N),\mathrm{TaQ}(D_0,N),\mathrm{TaQ}(K D_0,N)\big)
     =(9,-1,1,-9).
\]
和除以四为零：没有一个根通过两重正号守卫。因此不论第四行如何变化，\(J_{\rm cut}=0\)。

脚本逐一检验各求根多项式次数未降、非零常数项、无重性、所有用到的判号互素性及有理式的除数；\(L_{51}\) 另以 51 次范数及其替列式的实 Cauchy 指数计算。全部条件在足够小的 \(V\) 稳定：指数或判号变化须有重根、守卫过零或根从端点逸出。这里次数为原式的一般次数且首项非零，根不会经无穷远改变；涉及穿过零的判号也均有非零守卫。开性只用于依赖 \(B\) 的有限组条件，绝不对变动的 \(R_7\) 作无限次开集交。

## 2. 两次消元：在整条正轴上计数

对每个 \(B\) 定义 \(f_0\) 为固定 \((Y_7,Y_8)=(\eta_*,u_*)\) 时的同一多项式，不固定 \(B=B_*\)。根式一次系数是 \(-w/2\)。在第九个系数里，第九位的 \(R_7\) 直接进入，第八位的 \(R_8\) 还要乘逆根式的一次系数 \(w/2\)。因此
\[
  f=f_0+\Lambda w-a w^2,\qquad
  \Lambda=\frac{\eta_*-\eta}{2\tau},\quad a=\frac{Y_8-u_*}{4\tau}.
\]
令
\[
  D=w f_0'-2 f_0,\quad E=w D'-D,\quad G=D/w,\quad
  P_\Lambda=f_0/w^2+\Lambda/w.
\]
在 **\(w>0\)** 上
\[
 \frac f{w^2}=P_\Lambda-a,\quad
 P_\Lambda'=\frac{G-\Lambda}{w^2},\qquad G'=\frac{E}{w^2}.                \tag{4}
\]
两个分母都是正数。三多项式 \(f_0,D,E\) 次数均为九，首项依次
\(-715/65536,-5005/65536,-5005/8192\)（来自 \(\sqrt{1-wv}\) 的最高 \(w\) 次幂）。中心常数项依次 \(-153/256,153/128,-153/128\)，在 \(V\) 内符号不变。这同时证明
\[
 G(0^+)=+\infty,\quad G(+\infty)=-\infty,\quad
 P_\Lambda(0^+)=P_\Lambda(+\infty)=-\infty
\]
对**每个**有限 \(\Lambda\) 均成立，无需选对所有 \(\Lambda,a\) 共同的有限截断。未将 \(w=0\) 计作根。

中心 Sturm 链给出 \(E\) 恰有四个正根 \(r_1<\cdots<r_4\)，全单。依次用开区间 \((j,j+1)/10^6\) 隔离：
\[
         j=83096,\quad8548985,\quad20291908,\quad31217212 .
\]
记 \(\gamma_i=G(r_i)\)。逐项有理区间外包 \(D\) 再与正分母比较，得
\[
 \gamma_1>41,\quad\gamma_2<2450000,\quad
 \gamma_3<-100000000,\quad\gamma_4>900000000.
\]
严格的区间端点异号、区间界、次数、平方自由和非零常数项共同保证整个 \(V\) 上同样成立（必要时缩小 \(V\)）。\(G\) 的五段单调性依次为降、升、降、升、降。中心处
\[
      (\eta_*+6200)/(2\tau)<41,\qquad
      (\eta_*+330000000)/(2\tau)>2450000,
\]
也保持严格。于是 \(G=\Lambda\) 的不同正根数如下：

* 若 \(\eta\ge-6200\)，则 \(\Lambda<\gamma_1\)。从零至 \(r_2\) 没有根。按 \(\Lambda<,=,>\gamma_3\)，总数依次为 \(1,2,3\)。
* 若 \(\eta\le-330000000\)，则 \(\Lambda>\gamma_2\)。在 \((0,r_1)\) 恰有一根，\([r_1,r_3]\) 没有根。按 \(\Lambda<,=,>\gamma_4\)，总数依次为 \(3,2,1\)。

极值相切只计一次。由 (4) 和 Rolle 定理，\(m\le4\)，与 \(Y_8\) 的大小无关。更具体地，把 \(G=\Lambda\) 的不同正根依次记为 \(t_1,\ldots,t_k\)，令 \(p_i=P_\Lambda(t_i)\)，\(p_0=p_{k+1}=-\infty\)。则
\[
 m=\#\{i:1\le i\le k,\ p_i=a\}
   +\#\{i:0\le i\le k,\ \min(p_i,p_{i+1})<a<\max(p_i,p_{i+1})\}.
\]
这由开区间内的严格单调性成立，包含相切和等高情形。一般位置 \(f\) 的正根均简单，因两端同号，只有 \(m=0,2,4\)。

## 3. 从计数到闭包

在 (2) 对应的一般位置，\(I_A\ge6-4=2\)，故 \(K_{\rm raw}>0\) 的无序实原像至少两个；每个有两种有序实提升。在有限 étale 且避开原门回读分母的共同开集上，它们都是正则且有真实六乘法表示。不能把净有向数当作所有实原像数，也不能在读出守卫失效、\(f\) 多根、低槽判号为零或有限正则图退化时直接照搬此真像断言。

对 (1) 的任一例外点，允许全部目标坐标微动；两段的开内点都在上述一般位置稠密可取，等号端点也可从相应内侧逼近。故原点在完整首一中心化目标空间的 A 真像闭包内。若余下标签一般而只让 \(Y_3\) 变化，按上游定理还可在同一直线内避开有限例外值；本页不要求任意固定的特殊高标签都具有该性质。

## 4. 复现

Python 3.11+、`python-flint==0.9.0`，断言开启。默认离线核验内置的原始符号多项式特化（仅除以正有理内容），重新生成根式、Sturm 链、全部区间有理界和符号和：

```sh
python3 -B verify-j05-a-two-tails.py
```

完整跨核另需 SymPy 和上述固定提交的源码。令 `D` 为该提交的 `MultiplicationBudget/degree32` 绝对目录：

```sh
PYTHONPATH="$D/synthesis:$D/a_exchange/boundary_chart:$PYTHONPATH" python3 -B verify-j05-a-two-tails.py --cross
```

跨核逐项由 `a_index_zero.py` 重生 13 个缓存多项式，比对每个带符号系数；在 J04 参考点由符号查询和有理隔离复核九项 \((1,5,6,0,-1,0,-2,0,2)\)。原 `intervals` 的 \(L_{51}\) 槽写有固定数值，故**另**调用二元结式和隔离程序 `ray.signed`，输出 \((3,4,1,5)\) 才验收该项。最后验证尚未特化的六槽依赖和 `a_index_lines.check` 的读出斜率。参考点的形式指数 8 本身不作为该点落在全部正则守卫上的证据。分析延拓、Rolle 和通用图引用属经典证明，非端到端 Lean。
