# 第十章多项式铅笔的计算模型、极化乘积和读出

本文记录 `StructureCompetition.PencilSelection.Families` 导入的第一批 14 个模块。原稿固定为 `084c682fdabdd61b3dacb44b6bfecb195a22f322`。主文 `MultiplicationBudget/general-degree/PENCIL-SELECTION.md` 的 Git 对象是 `b00132464f4a4d4969dde75536d2f2c88afa66c5`。相关引理取自同目录的 `PENCIL-44.md`、`PARALLEL-REPAIR.md`、`POLAR-CUBIC.md`、`ONE-DIRECTION-SHARED.md`，宽度命题对应 `StructureCompetition/SHARED-READOUT.md` §3。

**已得结论**　任取实系数的指定前缀
$$
 L=X^4+dX^2+eX,\qquad H=X^8+\sum_{i=1}^6 h_i X^i,\qquad T=HL,
$$
$$
 E=\langle1,X,X^2,X^4\rangle,\qquad U=E+\langle H\rangle,\qquad V=U+\langle T\rangle.
$$
设 $u=h_6-2d,\ v=h_5-2e,\ h=h_3-2de-ue-vd$。任意这些参数下，四个实乘法门给出 $V$。若 $h\ne0$，则 $V^2$ 中任一目标单独读出只须再加两个并行乘法，且四个操作数都能取为首一十二次式。给定 $F,G\in V^2$，$F$ 首一二十四次且 $\deg G<24$ 时，三个新增并行乘法可同时读出 $V+\langle F,G\rangle$。这里平方空间是所有乘积的**线性张成**，并未假定其中每个元素本来就是一个乘积。

## 对应的定义与证明

- `Program` 的每次 `gate` 取两个属于旧实线性子空间的多项式，把其乘积加入空间。两操作数允许使用全部前序结果。初始空间恰为 $\langle1,X\rangle$。`program_dimension` 和 `program_degree` 对任意 $n$ 个门分别给出维数不超过 $n+2$ 和次数不超过 $2^n$。计算全程在普通多项式环内进行。
- `Prefix` 先存 $X^2,X^4$。取 $a=(h_6-1)/2,\ c=h_3-ah_5,\ b=h_5-c$，第三门用 $(X^4+(a+1)X^2+bX)(X^4+aX^2+cX)$，与 $H$ 之差属于 $E$。第四门为 $HL$。`rank_V` 得到六维。另加次数分别为 24、20 的两个元素就得到八维。
- `Low` 的 `low_product` 对 $\mathcal D=\langle LX^2,LX,X^3\rangle$ 内的任意元素，给出一个只用前两门的乘积及旧读出。对 $cLX^2+d'LX+e'X^3$，若 $(c,d')\ne(0,0)$ 就令 $ad'+bc=e'$，用 $(L+aX^2+bX)(cX^2+d'X)$。若两系数都为零则用 $(e'X^2)X$。高于六次的所有行保持不变。
- `Crossing` 把连续函数在极限参数下的非平凡仿射变号转化为每个充分小参数下的实根存在，同时允许任意在该点的一个邻域成立的条件。
- `Polar` 与 `Coordinates` 证明 `PARALLEL-REPAIR` §1 的满射性。依次取 $H^2,HX^2,HX,LX^2,LX,X^3$ 六个坐标。利用 $L^2+uLX^2+vLX+hX^3\in U$ 展开两输入的乘积，`polar_identity` 显式给出与这六项之差。给定目标 $(p,i,j,x,y,z)$，取两组 $H,L,X^2,X$ 坐标为
$$
 (1,tw,b,c),\qquad(p,1/w,i-pb,j-pc).
$$
令 $D=1-ptw^2,\ X_0=(x+ut-wti)w,\ Y_0=(y+vt-wtj)w$。在 $w>0$ 且 $D\ne0$ 时，取 $b=X_0/D,\ c=Y_0/D$，只剩一行
$$
 (z+ht)D^2-D(X_0j+Y_0i)+2pX_0Y_0=0.
$$
在 $w=0$ 该式为 $z+ht=0$，且 $D=1$。`positive_crossing` 给出正 $w$ 和有效分母。该证法也覆盖 $p=0$，完全没有除以 $p$。这里未要求解随数据解析变化。
- `Square` 对子空间乘法进行归纳，得到任意 $U^2$ 元素模 $V$ 可用一个 $U$ 中的真实乘积表示。又将任意 $V^2$ 元素写为 $aT^2+TA+B$，其中 $A\in U$、$B\in U^2$，并证明 $a$ 正是第 24 行。
- `Individual` 的 `individual` 允许将最初的个体构造加强到两对首一十二次输入。若 $a=0$，取 $fg\equiv B\bmod V$，用 $(T+f)(T+g)-(T+f+g-A)T$。否则先除以 $a$ 归一，把归一后的系数记为 $A,B$。取 $D=A/2$ 及 $fg\equiv B-D^2\bmod V$。两乘积 $(T+D\pm f)(T+D\pm g)$ 的平均满足要求。这里只保留一项指定读出。
- `Marks` 的 `mark` 指 $F+tG$ 与一次首一十二次式乘法的结果相差旧读出，`separated` 要求两个有限实位置不同且间距超过指定实数。`program_marks` 证明两个真乘积恰好给出 $V+\langle F,G\rangle$，直接用位置之差作插值分母。
- `Simultaneous` 写 $F=T^2+2TA+M,\ G=TW+N$，取 $fg\equiv AW-N\bmod V$。两个乘积
$$
 (T+A\pm sW)^2-(f\pm sg)^2
$$
对任意非零 $s$ 都在 $F_1\pm2sG$ 两处给出真标记，其中 $F_1=T^2+2TA+A^2-f^2+s^2(W^2-g^2)$。于是精确保持 $G$，而 $F-F_1\in U^2$ 能用第三个并行乘法消去。`simultaneously_three` 和 `simultaneously_seven` 给出完整的实际程序。这个中间误差允许整个 $U^2$，未声称它已经在原稿较小的 $\mathcal D$ 中。
- `Directional` 的 `restore_directions` 从两个明确的低阶修复条件推出项目式 (1)。有限方向须保持 $A+\tau G$ 并只改 $G$ 的三个低坐标。无穷方向须保持 $G$ 并只改 $A$ 的三个低坐标。前一情形用 $\tau=b_0+b/a$，由 $G'=G+e$ 恢复 $F'=F-(b/a)e$。`selected_high`、`selected_six` 给出全多项式组合及高行严格保持、任意分离、两门加共同前缀的真实实现。`lower_product_output` 对 $Y=FG+v,\ v\in V$ 给出七门结果 $Y+dG$ 及所有行 $n\ge27$ 不变。该式没有保证输出等于 $Y$ 或逼近 $Y$。

## 欧氏模型与量词

`Coefficients` 采用 $\mathbb R^{65}$ 的欧氏范数，包括次数 25 至 64 的所有行。每个六门程序的全部读出都在该空间内，系数映射单射且保维。更高预算先将输出空间与次数不超过 64 的多项式相交，绝不剪掉任何系数。`startsWith` 要求先给指定四门空间，`retains` 只要求最终空间含它。`markedPrograms` 要求两处真标记。

`Readout` 的 `Pencil` 只存 $h\ne0$、$F,G\in V^2$、首一和次数 24、20。对任一这样的数据，`adaptive_six`、`six_upper`、`zero_seven` 直接给出自适应六门误差为零、正整数 $k$ 的上界 $\sin(\pi/(2k))$ 和七门共享误差为零。`six_zero_iff` 对每个 $k>0$ 证明六门共享误差为零**当且仅当** $W$ 本身在全体六门读出空间的逐秩闭包中。关键一步为 $\dim W=8$，而该闭包中所有空间维数不超过八。

`strict_penalty` 和 `all_norms` 以 $W$ 不属于该闭包为明确假设。`Families` 在此前提下对两种前缀约束给出不同族各自的首项积分与渐近最优经验概率弱收敛。对真标记族还明确要求 `selects`。各族均先限制再取闭包。

## 作者复验与范围

按以下顺序编译目录 `StructureCompetition/PencilSelection/`。

`Program Prefix Low Crossing Polar Coordinates Square Marks Individual Simultaneous Directional Coefficients Readout Families`

Lean 4.37.1 提交 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`，依赖锁 SHA-256 为 `73f3652fd83cfbc77796adecb06d33d43b0cde2ef36cb9beff2ea9d7515b59c4`。14 份源码共 1506 行。按路径升序连接小写 SHA-256、两个空格、从 `StructureCompetition/` 开始的相对路径和 LF，清单 SHA-256 为 `fcbdaec9f079549d15a56beb24caf45b713c2fd099580b8a3733e5890ef04f3b`。

单线程执行 `lean --trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false`。单导入 `Families` 核对 153 个公开具名证明。另用 `import all` 核对 350 条互异模块常量，含 222 条定理常量和 153 个具名证明，`collectAxioms` 与逐项 `#print axioms` 返回一致，限于 `propext`、`Classical.choice`、`Quot.sound` 的子集。14 个模块逐项 `leanchecker -v` 重放通过。上述检查属于作者自检。

此批未证明任意四十四次目标存在满足所有条件的实弱解、两个低阶修复条件本身、六门闭包的具体排除、解析选取及一般目标的五门排除。未推论预算极值。
