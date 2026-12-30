# 四位置删列与三位置后的任意多独立余数

配合 [CycleFour](../CycleFour/README.md)。以下核验的是标量表的组合与代数环节，两条主声明分别从不同的数学输入出发。

## 四位置上界

[FourWidth.angular_bound](./FourWidth/Height.lean) 对交换环 $R$、有限个商 $D_i$、有限环 $K_i$ 以及映射 $\pi_i:R\to D_i$、$\rho_i:D_i\to K_i$ 作如下假设。

* 全部 $\pi_i$ 联合单射。每个 $\ker\rho_i$ 中的元素都能提成 $R$ 中仅在该分支有值的元素。这是 [Contacts](./FourWidth/Height.lean)。
* $D_i$ 中有 $p_i$，使每个非零元素是一份非负整数幂 $p_i^n$ 乘单位。这是 [Parts](./FourWidth/Angles.lean)。给正整数 $c_i$ 使 $\rho_i(p_i^{c_i})=0$。

因此可以用离散赋值环、赋值参数和导子内的单支提升代入。定理对任意有限有序位置集和表 $z$ 给出同一份保留位置集 $T$，满足
$$
           |T|\le 3^{3^{|B|}}\prod_{i\in B}(1+c_i|K_i|).
$$
这里 $B$ 是分支集，有限颜色中允许把整个有限环值都算上，略宽于只数单位的手证。给任何整表关系 $t$，都有支撑在 $T$ 的关系 $u$，使 $t-u$ 已在全部四位置关系生成的子模内。

[角分量](./FourWidth/Angles.lean)给出颜色和高度比较；[同向链](./FourWidth/Chain.lean)用长度一至三的末端状态作鸽巢计数；[逐支差值](./FourWidth/Branch.lean)在各投影上取得仅用首尾的表达式再拼回；[删列](./FourWidth/Table.lean)与[组合上界](./FourWidth/Upper.lean)完成任意有限位置数的归纳。

## 三位置下界

[three_separate](./FourWidth/Ranks.lean) 在具有三份整环投影、相同剩余映射的环中，假设有两两乘积为零的三枚元素 $X,Y,W$，各自在指定分支非零，公共剩余映射满到 $K$。对任意 $n$，在 $n+3$ 个位置取
$$
            z_i=X^{i+1}+Y^{n+3-i}+W,\qquad 0\le i\le n+2.
$$
则可按 $K^n$ 取一族实际关系，每一条均由四位置关系生成，两条的差能由三位置关系生成**当且仅当**参数相同。因而当 $K$ 是有限域时，三位置余商至少有 $|K|^n$ 个元素。

[arbitrary_rank](./FourWidth/Gluing.lean) 直接取一个整环 $D$ 经满环同态 $\rho:D\to K$ 降到 $K$，给定一枚核中的非零元。它构造三份 $D$ 在 $\rho$ 下取值相同的子环以及三枚分开支撑的元素，再应用上一结论。该定理的结论是不同剩余向量的精确可辨认性，没有将所选代表映射声明为线性映射。

[首尾引理](./FourWidth/Ends.lean)、[两与三位置](./FourWidth/Lower.lean)、[具体幂表](./FourWidth/Powers.lean)和[每坐标见证](./FourWidth/Witness.lean)是两份下界声明的主要依赖。这里没有假设一份有限样本的枚举覆盖所有长度。

## 复算及未覆盖项

在本目录以 Lean 4.37.1 执行
```powershell
python verify.py --packages '../Lean/.lake/packages'
```

[核验脚本](./verify.py) 固定各依赖的提交，以 `--trust=0 -j1 -DwarningAsError=true` 从空临时目录重建，审计 73 份声明及 [43 条证明路径](./PATHS.txt)，再做 13 个本地模块的内核回放和入口 `leanchecker --fresh FourWidth.Audit`。公理白名单限于 propext、Classical.choice、Quot.sound。记录见 [AUDIT.txt](./AUDIT.txt)。

本包的上界端点是统一保留有限位置集，下界端点是按任意 $K^n$ 给出区分族。一般高秩表的子式选择、从删列到商的有限阶数、完整局部化、受限几何输入的最少补充份数及有理霍奇类实现仍使用 [CycleFour 的手证](../CycleFour/07-依据与核验边界.md)。
