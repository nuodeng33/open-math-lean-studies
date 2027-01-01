# 卷积因子尺寸及秩一余项的 Lean 核验

对应 [283](./283-curve-group.md) 第四节。见 [终端定理](./SpineRank.lean)、[尺寸计算](./SpineNumbers.lean) 与[取界](./SpineBound.lean)。本包只导入 Lean 标准库，重编脚本沿用同一份 Lean 4.37.1 和 mathlib 依赖目录检查。

令 $a\in\{5,7,9,11,13,17,19,23\}$。$n=3a(a-1)+90$。每个投射张量积候选给
$$
           de=n,\quad 2\le d\le e,\quad d+e\ge62,
        \qquad 2ade=xe^2+yd^2,\quad x,y>0 .
$$
任意尺寸满足这组整数式时，KSSpine.listed 由 $n\le1608$ 推出 $d<41$，由正性推出 $e<2ad$，并把 $(d,e)$ 送入定义中实际计算的候选表。KSSpine.numeric 用内核规约与整数算术证明唯一可能为
$(a,d,e,x,y)=(19,6,186,1,217)$。

秩一时的剩余关系是存在非负整数 $b,f$，使
$$
                d^2=1+2b+f,\qquad (-1)^f=1 .
$$
这里 $b$ 是自逆点之外的成对非平凡单值数，$f$ 是自逆点上的非平凡单值数。KSSpine.no_tensor 证明只要在 $x=1$ 时有这份关系，前面的全部数值式不可能同时成立。

[重编脚本](./spine-replay.py)、[公理列表](./SpineAudit.lean)、[证明项路径](./SPINE-PATHS.txt) 和[原始记录](./SPINE-VERIFIED.txt) 配套。四份本地模块均经单线程信任级别零重编，八份定理只用 propext、Classical.choice、Quot.sound 的子集，终端到其余七份的路径、局部内核与 leanchecker --fresh 均通过。四份源码和只读路径检查器的五个哈希已逐一读回核对。

一般秩、Euler 数、带号单值、亏秩点集及其维数关系的**几何来源**仍由 283 的手证给出，不在这个包中。285 的有理点及 286 的群论亦未在此形式化。
