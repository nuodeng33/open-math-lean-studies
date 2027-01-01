# 七段可独立核查的有限运算

[ReachProof](./ReachProof/ReachAudit.lean) 对前几组中的离散运算给出 Lean 4.37.1 证明。所有陈述以源码中的定义和量词为准。每个入口分别证明如下内容。

| 模块 | 从哪些具体数据推出什么 |
| --- | --- |
| [ReachFiber](./ReachProof/ReachFiber.lean) | 第 181 份的颜色平衡方程迫使任一非空子表为全表，计算总长度和指数下界。形式化直接从两列计数及三份头部条件和交叉递推开始。 |
| [ReachHankel](./ReachProof/ReachHankel.lean) | 第 188 份两张表的全部合法下标重合条件，等价于同一列反对角数值同时实现两表。条件包括 $a>m\ge1$。 |
| [ReachCritical](./ReachProof/ReachCritical.lean) | 第 200 份两个奇部恒等式在特征零域上强制 $p_\mu=0,r_\lambda=0,r_\mu=p_\lambda$ 及余下求和项，再用平移、缩放的四条等式消去残余二次式系数。 |
| [ReachCurve](./ReachProof/ReachCurve.lean) | 第 205 份的两界推出最小实际次数及取等条件。第 206 份分歧计数与维数不等式强制所有额外损失为零。 |
| [ReachNorm](./ReachProof/ReachNorm.lean) | 第 210 份整双曲平面的任意正负整数费用调节，显式控制全部坐标。 |
| [ReachWindow](./ReachProof/ReachWindow.lean) | 第 211 份最近范数的上界。有 $m=a^2+3b^2+\delta$ 且 $\delta^4\le4608(m+1)$，余差用上一模块在整平面精确填入。 |
| [ReachGap](./ReachProof/ReachGap.lean) | 第 196、199 份交叉矩形的维数二分及等号，第 215 份相邻二进尺度的最大落差。 |

[审计记录](./ReachProof/AUDIT.txt)包括八份本地模块的单线程零信任重建，二十二条定理的标准三公理白名单核查，十四条实际证明依赖，本地内核逐份重放及全新重放。[独立脚本](./ReachProof/verify.py)可按第 176 份同样方式复验。

这不包括交替投影的实际非零性、周期微分到下标表的几何推导、代数对应和端同态整格的构造，也不包括全局积分及格点计数。它们仍属手证，不能据此称一般霍奇猜想或整组变分结果已经完成端到端形式化。
