# 第十章铅笔选择补篇五　四项首部检验与二输出分离

原稿固定于 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 `MultiplicationBudget/general-degree/PAIR-OBSTRUCTION.md` 第 1–4 节和第 5 节的有理解例。沿用[计算模型](PENCIL_SELECTION.zh.md)与[二输出距离和恢复](PENCIL_PAIR.zh.md)中的普通实多项式、同一六门程序和两条读出分别不高于 24 次的条件。命名空间为 `StructureCompetition.PencilSelection`。

## 可直接使用的结论

`pair_obstruction` 给定前缀 \(P\) 和 \(F,G\in V^2\) 首一、次数分别为 24、20。设四项 `PairGuards` 成立且 \(W=V+\langle F,G\rangle\) 的系数像不属于整个六门读出空间族的逐秩闭包。则对所有 \(f,g\in W\)，只要二者模 \(V\) 独立便有 \(\rho_{24}(f,g)>0\)。操作数和中间乘积没有额外次数限制。正数可以随所取向量变化。采用原稿式 (7a) 直接恢复六维空间，此处无需 \(h\ne0\)。

`pair_dichotomy` 加上 \(h\ne0\) 得到
\[
 0<\rho_{24}(f,g)\ \Longleftrightarrow\ f,g\text{ 模 }V\text{ 独立},\qquad
 \rho_{24}(f,g)=0\ \Longleftrightarrow\ \text{同一个真实六门程序可读出二者}.
\]
后一性质使用单项精确程序同时保留 \(V\)，故任一模 \(V\) 相关的第二读出可用线性组合复原。

`shared_pair_dichotomy` 和 `shared_pair_positive` 将结论无条件用于 `ThreeShared.W` 及指定 \(A,G\)。先用 `six_window` 确认 65 系数空间下全六门族与可变窗口在 \(d=64\) 完全相同。假若整空间在闭包，`ThreeShared.extract_flag` 给出极限旗，矛盾于 `ThreeShared.no_flag`。同时四项检验全部由下表中的真实多项式运算给出。`genuine_feasible` 是另一个通过全部检验且同时可达的例子。

|量|`ThreeShared` 分离例|原稿第 5 节可行例|
|---|---|---|
|\(H,L\)|\(X^8+X^6+X^3,\ X^4\)|\(X^8+X^3,\ X^4\)|
|\(T,R\)|\(HL,\ H+X^2+X\)|\(HL,\ H+L+X^2+X\)|
|\(F,G\)|\(T^2-R^2/4,\ TR+LX^2\)|\(T^2,\ TR\)|
|\(A,B,C,D,I,J\)|\((-1,-1,3/4,1,-1,0)\)|\((-1,-1,1,1,2,3)\)|
|\(\alpha,\beta\)|\(1/2,1/2\)|\(1/2,1/2\)|
|\(k,m\)|\(-125/512,-19/32\)|\(-17/512,-31/32\)|
|式 (6) 的行列式|\(-87/512\)|\(31/32\)|
|联合距离|严格正|等于零|

计算中用 `InitialRows` 和 `QuotientRows` 逐格验证至降阶 11 的有限表。第一例将首因子乘 4 后按整数系数展开。第二例的实际两个门为 \(T^2,T(T+R)\)，相减得到 \(G\)。`guarded_contrast` 同时给出上述两种行为。四项检验本身尚不足以断言联合分离。

## 余下的程序历史

将 \(F/G\) 的 \(X^{4-n}\) 系数记作 \(r_n\)。`HeadSeries` 在幂级数环中先按 24 和 20 反转，利用常数项一取逆，得到精确商及三角递推。\(A,B,C,D,I,J\) 分别对应 \(n=6,7,8,9,10,11\)。首部检验为 \(A\ne0,\ B\ne0,\ \chi\ne0\) 及 `mixedMinor` 非零。这里 \(\chi=Q_5+Q_2 Q_3,\ Q=[G]-\frac23[F]\)。在弱解上 `weak_chi` 将其写成 \(2(2w+h-uv)/9\)。

1. `SixPair.small_serial` 处理第四峰不超过 12 的串联程序。一个次数至多 4 的乘数消去高部，余量次数至多 16，因此 \(A=0\)。十峰已由旧批证明必属串联。
2. `SixPair.direct_zero` 处理十六峰的两项直接程序。包括两个 24 次乘积相消得到 20 次的历史。\(S\) 是十六次首一代表，等于两个八次操作数平均值的平方加最高 8 次、缺第 7 行的项。对中心化乘积的第 2、3、5 个对数降阶按加法计算，所得 \(Q\) 必是一个四次式的三元组，故 \(\chi=0\)。四次项的二次、一次系数可独立变化。
3. `SixPair.mixed` 处理十六峰的串联程序。设中心四次式为 \(Q_s=X^4+\alpha X^2+\beta X+s\)、\(L_c\)。得到精确的
   \[
     G-SQ_s,\qquad F-GL_c-S(\gamma L_c+b)
   \]
   均至多十二次、缺第 11 行。允许 \(\gamma\) 任意。`MixedShape.rows` 推出 \(r_5=0\) 及原稿式 (3) 五个恒等式。`MixedRows.parameters` 只除以 \(2A,2B\)，恢复式 (4) 的 \(\alpha,\beta\)。
4. `SquareRows` 与 `Residues` 直接按有限行处理式 (5)。记 \(H\) 为上面的八次平均，\(G-H^2Q_s\) 同样至多十二次且缺第 11 行。只保留降阶 \(2,3,4,5,6,7,9\)。第 8 个降阶乘以缺失的第 1 个降阶，不影响第 9 个。用去掉常数项的四次式除，按平方递推取正首项平方根。若 \(w\) 为商的七行，\(b_i\) 为根的前六行，则
   \[
    k=\tfrac12(w_9-2b_2b_7-2b_3b_6-2b_4b_5),\qquad
    m=-\tfrac12(b_5-\alpha b_3-\beta b_2+2\alpha\beta).
   \]
   `HalfRows.restriction` 精确证明 \(k+s m=0\)。结合式 (3)，`SixPair.mixed_zero` 得式 (6) 的行列式为零。不需要中间量 \(\gamma,s,S\) 收敛或有界。
5. `PairGuards.eventually` 对首一标准对的逐系数收敛转移四个严格检验。`PairGuards.ordinary` 仅余十二峰且两项直接的情况，`PairGuards.closure` 接回先前的极限恢复定理。

## 对独立输出变换的适用性

给 \(F,G\) 分别加固定旧向量 \(x,y\in V\)，记 \(\lambda=y_{12}\)。`old_quotient` 将反转后的商差写为 \(X^8Z\)。`old_series_rows` 逐项给出 \(Z\) 的四行
\[
 -\lambda,\quad 0,\quad \lambda(u-r_2),\quad\lambda(v-r_3),\qquad
 u=G_{18}-F_{22}/2,\quad v=G_{17}-F_{21}/2 .
\]
因此 \(\alpha,\beta,k,m\) 不变，行列式末列恰加中列的 \(\lambda\) 倍。`PairGuards.old` 还用弱解的对数降阶处理 \(\chi\)。两项均可独立加旧向量，读出空间本身由 `old_plane` 保持。结合可逆变换、首一化及平移，才得到所有模 \(V\) 独立二向量的分离。

仍需另证原稿 ONE-DIRECTION 所述每个 44 次目标的同一弱解、数值盒上的全部严格检验和整空间障碍。这里未由一个固定铅笔的分离推导任一完整预算的不稠密性。式 (8)–(10) 的变动因子距离比较不在本批内。

## 作者核验

沿用 [上一批](PENCIL_PAIR.zh.md) 固定的 Lean 4.37.1 和依赖。基线 118 份保持逐字节一致。按三段增加 13、11、8 份，最后一段另引入 19 个 `ThreeShared` 上游。通过前段已核对制品的逐源比对复用，在新项目输出目录单线程严格编译，逐模块加锁 `leanchecker -v` 重放。首版两例分别生成分段表的自动方程，导致同名检查失败，已改用单个显式表恒等式。合并两例时另有三个值与类型都相同的自动方程，故将最终入口连接到共同的对照定理，重新编译和重放变动文件，复查未变的源及其 `.olean` 逐字节一致。最终全导入无重名。

新模块为 `DirectGuard GenuineGuard GenuinePair GenuineRows HeadSeries InitialRows Logarithms MinorLimit MixedElimination MixedGuard MixedRows MixedSeries MixedShape OddRows OldColumn OldQuotient OldRows OrdinaryGuard PairDichotomy PairObstruction QuarticSeries ResidueLimit Residues SerialForm SharedGuard SharedPair SharedRows SixteenDirect SixteenModel SmallSerial SquareRows WeakDrops`。按 `StructureCompetition/PencilSelection/` 起算的排序路径清单，新增 32 项 SHA-256 为 `bc77cfaf8c543ef111ccc35dfacb145b3182b3f44c092c0b3ed1e7d85c6455a6`，合并 150 项为 `323525856fc52b732278277e5a3eb65d87824d7173cbc4d039abaac564e0dd0f`。最终入口为 `FiniteCover` 和 `GenuineGuard`。后者经 `SharedPair` 引入 `ThreeShared.Nested`，由其引入 `Sixth`。严格参数为 `--trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false`。

本次实际新增重放 51 个项目模块。新增 146 条具名证明，累计 929 条。全导入核对 2,622 个互异常量，其中 1,700 条定理常量。`collectAxioms` 与逐项 `#print axioms` 一致，131 项无公理，147 项仅 `propext`，4 项仅 `propext` 与 `Quot.sound`，2 项仅 `propext` 与 `Classical.choice`，2,338 项仅三项标准公理。独立审查另计。
