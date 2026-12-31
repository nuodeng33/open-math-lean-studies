# Spin 计算的 Lean 核验边界

对应[第七十七份](./77-spin-congruence.md)的最后两段代数消元，以及把中心符号写成正负字的转换。实查记录在 [SPIN-PASS.txt](./SPIN-PASS.txt)，本机 Lean 4.37.1，mathlib 版本在日志首行。四个模块重新编译均使用 `--trust=0 -j1 -DwarningAsError=true`。三十二条声明通过公理检查，主定理只列 `propext`、`Quot.sound`。全部三十一条辅助定理到主定理的证明项调用路径已核对。四个本地模块均由 leanchecker 重放，再对审计入口作 `leanchecker --fresh`，均通过。

* [SpinAlgebra](./SpinAlgebra.lean) 只取结合含幺环，允许不交换。给定 $e,f,g$ 满足 $e^2=f^2=0,\ ef+fe=1,\ g^2=-1$ 且 $g$ 与二者反交换，证明第七十七份的六因子负一恒等式。另设允许字母 $G$ 由平方零元组成，含 $ge,gf$ 且可取负。$K$ 是含一及负一、对乘法封闭的谓词，含每个偶参数的 $1+2ka$，其中 $a\in G$。假设 $K$ 中每个元素至多差一个符号可写为 $1+a$ 的乘积。Lean 把这个符号也消去。没有将一般环的乘法假定为可交换或可除。
* [SpinLift](./SpinLift.lean) 实际作四项群交换子。用两类字母和这个交换子给出逐级修正的可逆乘子。$1+2^jX$ 中的一阶部分，若 $X$ 模二由标量和字母的和给出，则可右乘 $K$ 中元素使之模 $2^{j+1}$ 归一，逆乘子亦在 $K$。处理所有层时所需的输入是每个满足该整除条件的字的 $X$ 都有这样的表示，写作 `Tangent`。
* [SpinCRT](./SpinCRT.lean) 给出两部分同余的整数消元，包含奇数乘子的选取、不换序的乘积逆字以及互素整除拼合。输入 `Congruence` 为某个 $2^b n$ 主同余级上的字已在 $K$ 中，$b\ge1$ 且 $n$ 为奇数。主定理 `KSSpin.Source.level_two` 由以上输入得到每个模二归一、至多差一符号的字均落在 $K$。
* [SpinAudit](./SpinAudit.lean) 作公理审计。另有只读检查器 [SPIN-PATHS.txt](./SPIN-PATHS.txt) 和重放脚本 [spin-replay.py](./spin-replay.py)。同目录下用 `python spin-replay.py --packages <相应的 .lake/packages>` 可重建，要求 Lean 4.37.1 和脚本中锁定的依赖。

在具体应用中，结合环取整 Clifford 代数，字母为 $wa$，$a$ 本原迷向且 $(a,w)=0$，$K$ 取 $\widetilde J$。下列均为**手证或外部定理**。几何颈部的整指数、两个单值的满射、模二曲线识别、第七十六份的正常生成、整自旋群对 $\Gamma_0$ 的满射、Clifford 伴次及收缩、式 (3) 的外幂生成、$A$ 模二平凡推出提升 $U$ 模二归一，以及 Kneser 同余定理。尤其 `Tangent` 和 `Congruence` 的具体几何来源并未在 Lean 中重建。本包不等于整单值几何的端到端形式化。
