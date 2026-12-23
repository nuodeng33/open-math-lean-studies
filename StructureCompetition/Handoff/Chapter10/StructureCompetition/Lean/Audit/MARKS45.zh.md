# 第十章　45 维实系数问题中的双标记与七门程序

研究快照为 `3ffef6aeef231580e742e9387df715ab2098bb6a`。本篇对应 [NIL-PHYSICAL-44](../../../MultiplicationBudget/general-degree/NIL-PHYSICAL-44.md) 第 1 节、[NIL-SECANT-44-CHECK](../../../MultiplicationBudget/general-degree/NIL-SECANT-44-CHECK.md) 第 1 节与第 7 节的实乘法表、[QUARTIC-DIRECTIONS-44](../../../MultiplicationBudget/general-degree/QUARTIC-DIRECTIONS-44.md) 第 1 节、[NIL-SECANT-44](../../../MultiplicationBudget/general-degree/NIL-SECANT-44.md) 式 (4)。四份原稿的 SHA-256 依次为

```text
478d079164ecf36a5f0a2e90e52dbbd35d81350e84da436936948c23bb83e001
91d8e2fb69c2014ecf47da4874d207eac3174a495e4cbc56703a491917b039ba
53014819b57c8c998c9e061bed4d94a9fb44d867ee6ecb3b84e92032f5834963
01b7cf042019bc4057b3d6f18e9ad58e9b187f13966f4d1609fb077db7af49a3
```

入口 `StructureCompetition.Marks45.Ordinary`。本批覆盖从给定插值解到真实七门计算的步骤和全部位置条件，不预设位置非零、\(k\ne0\)、\(\pi\ne0\) 或导数非奇异。关于具体算例的秩、折叠、横截和区域计数另计。

## 1. 三十九个输入和两处标记

`Chart` 依次记录十一项 \((k,h,j,n,i,v_{\rm low},g,\ell,a_G,r_T,s_H)\)，十三个截距，十三个斜率和 \((\sigma,\pi)\)。`coordinates` 给出与 `Fin 39 → ℝ` 的线性同构，附双向恢复。十三项的顺序是
\[
 x,y,d,K_1,E_1,K_2,E_2,\phi_3,\phi_2,\phi_1,\phi_0,\phi_U,\phi_{U^2}.
\]
各取 \(l_i+vr_i\)。令 \(t=X^4+aX^2+bX+c,\ U=\tau X\)。`H`、`T` 用实际多项式乘法给出
\[
 H=t^2+kUt+nU^2t+gU^3,\quad
 T=t^3+U(ht^2+jt)+U^2(it^2+v_{\rm low}t)
   +U^3((g+nh+ki-2kn)t+\ell).
\]
将原稿第二操作数的一半记为 \(M\)，故 \(N=H+yt+K_1U+K_2U^2,\ M=T+(dt+E_1U+E_2U^2)/2\)。令 \(V(v)=xN^2+NM+vM^2+\phi\)，其中 \(\phi\) 加回全部六个自由读出。`expansion` 在整个多项式环中展开 \(V(v)=\sum_{j=0}^3 v^j P_j\)。`reduce_cubic` 进一步给出
\[
 G=P_0-\pi P_2-\sigma\pi P_3,\quad
 F=P_1+\sigma P_2+(\sigma^2-\pi)P_3-a_G G,
\quad
 V(v)-G-v(F+a_G G)=(v^2-\sigma v+\pi)(P_2+(v+\sigma)P_3).
\]
在两个相异实根处，即使一个为零也可按 `physical_recovery` 恢复 \(F,G\)。只须除以两根之差。`plane_secant` 证明所得两个方向和两位置原值连同旧读出的张成空间相同。`real_pair` 双向证明存在两相异实根当且仅当 \(\sigma^2-4\pi>0\)。`valueEquiv` 给出全部十三项仿射函数的线性双向恢复。重根仍可代入多项式延拓，不能充当两个实际位置。

## 2. 前四门的显式权重

前两门给 \(X^2,X^4\)，因此 \(t,U,U^2\) 都是旧读出。以 \(A=-a\tau^2,\ B=-b\tau^3,\ D=-c\tau^4,\ \mu=\tau^4\) 记实际乘法表，`table_rule` 证明 \(U^4=AU^2+BU+D+\mu t\)。第三门取
\[
 \beta=(n-1)/2,\qquad\alpha=g-k\beta,\qquad
 (t+\alpha U+\beta U^2)(t+(k-\alpha)U+(n-\beta)U^2).
\]
与 \(H\) 的差在 \(U^2,U^4\) 上，可由前两门修正。

写 \(p=h-k,\ q=i-n,\ J=t+pU+qU^2\)。`raw_residual` 保留 \(tU^4,U^4,U^5\)。`Table.residual` 用完整乘法表约化这些项，得到模前三级空间
\[
 T-HJ=x\,tU+y\,tU^2+z\,U^3,
\quad
 \begin{aligned}
 x&=j-nq(B-\mu k)-gq\mu,\\
 y&=v_{\rm low}-kp-nq(A-\mu n),\\
 z&=\ell+nq\mu g-gqA .
 \end{aligned}
\]
若 \(b_*=g-np-kq+2pq\ne0\)，取
\[
 d_*=(qx+py-z)/b_*,\quad e_*=x-(p-k)d_*,\quad f_*=y-(q-n)d_*.
\]
于是 \((H+d_*t+e_*U+f_*U^2)J\) 差一个已有读出即为 \(T\)。`Table.columns`、`solve_rows` 直接展开验算。即使三项 \(tU,tU^2,U^3\) 在某一特化时不独立，这个充分构造仍然成立。

## 3. 精确次数、两次实分裂和最后乘法

`Strict` 恰要求判别式为正，两根各满足 \(1-4vx(v)>0\)，以及 \(b_*\ne0\)。`arm_split` 用 \(\lambda=1+\sqrt{1-4vx}\ge1\) 验证
\[
   (\lambda N/2+v M)(M+(2x/\lambda)N)=xN^2+NM+vM^2 .
\]
这条单独的分解甚至允许臂判别式为零。`Table.marked` 为每根各用一门。`Table.sixth_program` 生成同一空间的 \(F,G\)，第七门为 \(FG\)。`output` 将 \(r_T T+s_H H\) 加回，`physical_program` 允许再加任意 \(E=\langle1,X,X^2,X^4\rangle\) 中的读出。

独立于各严格条件，`Inputs.heads` 证明 \(G,F\) 分别首一中心 20、24 次，输出首一 44 次且第 43 行为零。先用 `Head` 验证 \(H,T,N,M\) 的前两行。\(P_0\) 的头部来自 \(NM\)，\(P_1\) 的头部来自 \(M^2\)，\(P_2,P_3\) 次数至多 16、8，故相消风险已经逐项处理。

`ordered_trace`、`Table.recover` 再从实际的第五、第六门恢复 `PencilSelection.SixPair`，两门输入各自只用前四门。由 (7a) 恢复的空间恰为上述第四空间。`physical_image` 还允许任意输入平移、非零读出缩放及全部四个低读出，结论同时属于 `ordinaryImage` 和 `allSevenImage`。以上多项式实现并未要求 \(\tau\ne0\)。实际缩放槽坐标作为基才需要这个条件。

## 作者核验

全部严选 Lean 4.37.1，`--trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false`。分 5、10、7 模块三段，在新目录逐源比对后复用已检查的上游。22 个本地源逐项单线程编译并加锁 `leanchecker -v` 重放。101 个公开具名证明，273 个互异常量含 192 个定理常量，逐项 `collectAxioms` 与 `#print axioms` 相符。25 条只依赖 `propext`，248 条用三项标准公理。

按 `StructureCompetition/Marks45/` 起算的完整路径排序，`sha256sum` 行表摘要，首 5 源为 `62e031003f9630705f0fbe1e6a00105613531e5002a5d90abdc613d7d06ba638`，全部 22 源为 `9205d3ee687888ffefdc7a6e12b2f9f104173c7b1af804a0d8e04c9a5618f187`。

```text
Affine Arms Chart Coordinates Cubic CubicHeads Fourth Head HeadRows History
InputHeads Ordinary Pivot Positions Prefix Programs Residual Restoration Secant
Split Table Third
```
