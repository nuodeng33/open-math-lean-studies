# QuarticSpecialLean

对应 [QuarticSpecial](../QuarticSpecial/README.md) 的算术与关系部分。Lean 4.37.1，仅依赖 Lean 自带模块。在本目录执行

~~~text
python verify.py
~~~

[审计输出](./AUDIT.txt) 包含 37 个声明的公理检查、16 条证明项依赖、5 个本地模块与 fresh 内核回放。各模块在临时干净目录用 --trust=0 -j1 -DwarningAsError=true 编译，不采用原目录中的 olean。Windows 可选环境变量 QUARTIC_SPECIAL_LOCAL_GUARD=1 启用启动前内存检查。

- [Parity](./QuarticSpecial/Parity.lean) 把两条中心方程下的全部真子表整数生成严格判定为相同奇偶。首次奇方向不可生成，二倍可生成。
- [Profiles](./QuarticSpecial/Profiles.lean) 在两个域位置上求可用配置。对任意指标集，证明有共同端点的两份符号和在零点集合相同时重合，允许整体对偶。
- [Sharp](./QuarticSpecial/Sharp.lean) 在一般交换环中核对中点、乘积和锐常数的因式分解。本模块只核多项式等式，不含 Haar 积分与极限。
- [Links](./QuarticSpecial/Links.lean) 表示任意顶点集上的有限整数任务。允许所有偶任务及沿给定边的整数转移。选各分量代表点后，完整生成等价于推到各代表点的整数系数同时为偶。Lean 以作用在任意整数标签上的线性泛函表达向量相等和二倍可除；若有免费顶点，可将每份任务在该顶点补到总和零。

外部几何来源、霍奇张量分解、实数与紧群分析、各个霍奇猜想应用均未在此包完成端到端形式化。
