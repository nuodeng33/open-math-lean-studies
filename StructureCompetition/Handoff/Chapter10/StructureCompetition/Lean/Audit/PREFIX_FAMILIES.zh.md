# 第十章四乘积前缀的可达性和消元

对照研究提交 `9cb4492429ef0e7cd4545874d4c7b2ac36c991f2` 的 `MultiplicationBudget/general-degree/PREFIX-CONTACT.md` 第 1 至 3 节，以及 `AFFINE-PREFIX.md` 第 1 节。下文的预算只计算固定四乘积前缀之后增加的乘积。

## 目标与最大次数

`image Θ j r` 使用从常数项到最高项的全部 r+1 个实系数，要求最高项非零。开像取这个欧氏空间中的内点，稠密要求像的闭包包含全部非零最高项向量。`runs_iff` 允许用不足预算的程序。`runs.actual` 把每个结果接回从 1 和 X 开始的真程序。乘积和最终读出均不截断。

| 参数选择 | 追加预算 | 开像最大次数 | 稠密最大次数 | 入口 |
|---|---:|---:|---:|---|
| 有限非空菜单 | 0 | 2 | 2 | `zero_maxima` |
| 任意非空菜单 | 1 | 12 | 12 | `twelve_maxima` |
| 任意非空菜单，允许全部平移，可附加其他非零缩放 | 0 | 6 | 6 | `affine_first` |
| 同上 | 1 | 12 | 12 | `affine_first` |

有限菜单上界对联合闭包成立。每个固定空间给一个闭线性方程。若三次项存在，单独移动它形成的直线在每个方程上至多停留一点。有限并不能包含开集。`translate_six` 使用三阶 Hasse 导数确定缺行关于平移量恰好为三次，因而每个六次目标都可平移进入指定空间。`exact_one` 对每个前缀和每个 10 至 12 次实目标给出实际乘积及读出。

## 两次延伸的逆问题

`forbidden` 对任意菜单排除 21、23 次。`menu_elimination` 把次数大于 18 的首一输出双向化成平方差及旧空间读出。这里允许任意中间抵消。平方差的均值 M 次数只能为 10、11、12，半差 N 可取常数项为零。

`root_exists` 与 `RootAtInfinity.unique` 构造并唯一确定无穷远首一平方根的多项式部分 W。`sextic_zero` 处理 N 六次系数为零且 M 次数至少 11 的支路，推出 M 等于 W、余式十一行消失、十行为 N 五次系数的平方。

若 N 六次系数 a 非零，取 n=N/a，D=(M−W)/a²，原文的 t 为 1/a²。`Correction.ten`、`Correction.eleven`、`Correction.twelve` 给出 D 的显式公式。`filter_iff` 双向验证高五行与两个缺行测试，`last_unknowns` 恢复 n 的一二次项，`omit_square` 证明 11、12 两档可从旧空间测试中省去短平方项。`FilterData.realize` 把测试解还原成实际的两乘积延伸。这些命题本身没有得出两乘积预算的稠密和开像最大次数表。

## 局部复核

Windows Lean 4.37.1。按依赖顺序严格编译本组 23 个模块并逐一核对 `leanchecker -v` 重放列表。对 331 个声明逐项执行 `#print axioms`，其中含 107 个具名证明，公理均限于 `propext`、`Classical.choice`、`Quot.sound` 的子集。

本组源码按 LF 规范化。将模块全名映射到文件 SHA-256，按键排序输出紧凑 JSON 后所得 SHA-256 为 `3d202979090caef162223cdaff6bf96de8c81572d56c81b945ab6fc0e013789d`。私有逐声明核对记录摘要为 `49895c706fe13223ae03aea7628c95843fe34dca079a09e8954649488db7c5bc`。
