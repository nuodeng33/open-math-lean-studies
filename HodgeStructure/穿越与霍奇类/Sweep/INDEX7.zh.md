# 整支撑、符号次数与紧支撑分界的阅读和核验

本批为研究手证及有限代数部分的 Lean 核验。没有证明一般有理霍奇猜想。

* [第 62 份](../PeriodTest/62-integral-review.zh.md)核查整相对提升与角环面，给任意真支撑上的整推广。[第 63 份](../PeriodTest/63-coniveau.zh.md)由同一批环面处理全部系数的中次支撑限制，再分析有理支撑余维。[第 64 份](../PeriodTest/64-stack-review.zh.md)核查加权中心及单连通 AJ 构造。
* [第 65 份](./65-symbol-degree.zh.md)中，任意复射影光滑簇上非零不分歧模 $N$ 符号和的映射加权次数至少为 $N$。[第 66 份](./66-symbol-equality.zh.md)从方向锥的平衡推出满阶等号只能留下一项。
* [第 67 份](./67-symbol-cover.zh.md)为每个 $q$ 和 $\gcd(N,q!)=1$ 构造光滑射影紧化上的满阶等号实例。[第 68 份](./68-compact-threshold.zh.md)给该开覆盖中紧支撑提升的充要条件。紧支撑和任意全局来源要分别计算。

## Lean 检查到了哪一步

[核验包](./MassProof/MassAudit.lean)共 7 个本地模块，27 条定理，27 条经实际证明项检查的依赖路径。版本为 Lean 4.37.1，单线程，零信任重编，警告视为错误。对列出的所有定理核对公理子集包含于 propext、Classical.choice、Quot.sound。逐模块重放及独立入口的 fresh 模式均通过。脚本以八份依赖仓库及 CLI 的提交散列为准，数学库的既有编译产物作为构建输入。详见[日志](./MassProof/AUDIT.txt)和[检查器](./MassProof/verify.py)。

若依赖放在另一目录，在核验包目录执行如下命令，路径替换为本机已构建的 packages 目录。

~~~text
python verify.py --packages PATH_TO_PACKAGES
~~~

[MassWeight](./MassProof/MassWeight.lean)处理每项按绝对系数重复并把符号并入留数后的整三角不等式和取等符号。[MassWalls](./MassProof/MassWalls.lean)从有限面上的留数和零、每方向的次数预算及横跨面的连接性，推出包括无效角点在内的全部整读数关系。[MassOrder](./MassProof/MassOrder.lean)使用整读数的线性关系在泛点类中仍成立这一输入，推出总阶整除每项次数，并在满阶时只留一项。

[MassNorm](./MassProof/MassNorm.lean)核验任意交换环中无需消去非单位的二项式展开。[MassBound](./MassProof/MassBound.lean)在实际多项式商表示中证明 $J$ 被 $(g-1)^q$ 整除恰当且仅当 $\gcd(N,q!)=1$。[MassCells](./MassProof/MassCells.lean)从每条平面边的带号交数和零推出胞腔读数的理想整除及临界条件。证明路径的[独立只读检查](./MassProof/MASSPATHS.txt)不被定理文件导入。

几何上出现的光滑化、整留数与角环面比较、局部逆像次数、曲线上的实际跨面、范数留数同构、紧支撑外积和相交对偶仍是手证输入。这里没有声称几何命题已在 Lean 中端到端完成。
