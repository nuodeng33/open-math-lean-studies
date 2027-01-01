# 无迹辛张量的有限检验

入口是 [NodeSlant.recover](./NodeSlantRecover.lean)。对任意正整数 $g$ 和非负整数 $r$，一枚有理 $r$ 阶张量 $x$ 以 $2g$ 个字母的全体长 $r$ 字为坐标。每个字母的第一项为布尔值，分别标记两组辛基 $e_i,f_i$。

* `Harmonic` 要求任意两位置固定后，余下坐标上 $f_i,e_i$ 之和等于 $e_i,f_i$ 之和。即全部两槽辛收缩为零。
* `entry` 定义矩阵 $M_{ij}(t)$，固定各 $e_a$，把 $f_a$ 变为 $f_a+t(δ_{aj}e_i+δ_{ai}e_j)$。`symplectic` 证明矩阵保持辛型。`act` 用整张 Kronecker 乘方，所有位置施同一个矩阵。
* 若 $x$ 满足上述收缩且非零，则存在长度不超过 $r$ 的剪切序列，每步 $t$ 取整数 $0$ 到 $r$，使最终张量在某一个全 $e$ 字上取得非零值。

第一段证明 `row_square` 对不同位置给出平方和，`vanish_at_f` 处理导算子的共同核。`harmonic_raise` 与 `cap_raise` 控制迭代。`separate` 给长度上限。第二段用 `shear_eval`、`shear_term`、`sample` 从矩阵作用的有界次数直接恢复一次导算子。输入不含任何轨道张满假设。

这只核验有限有理线性代数。固定非零参数的再加强、分支曲线的闭路、几何支撑、代数循环及一般有理霍奇猜想均未在此包形式化。

## 独立复核

使用 Lean 4.37.1 和 [verify.py](./verify.py) 内指定版本的已构建依赖。传入各包的共同父目录。

```text
python verify.py --packages <path-to-.lake/packages>
```

验证器在空临时目录以 `--trust=0 -j1 -DwarningAsError=true` 重建 12 个本地模块。其中 11 个为数学模块，一个用于检查 82 个显式声明的公理，含 47 条定理。另检查从入口到其余 81 条声明的实际证明项路径、逐模块内核回放及 `leanchecker --fresh NodeSlantAudit`。本地结果见 [AUDIT.txt](./AUDIT.txt)。公理白名单为 `propext`、`Classical.choice`、`Quot.sound`，仓库版本检查使用 Git 提交号。
