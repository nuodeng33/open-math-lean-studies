# OrbitCo 核验记录与接口

对应 [514](./514-full-columns.md) 的线性部分。总入口 [OrbitCoMain.lean](./OrbitCoMain.lean) 中的 `OrbitCo.specialLinear`。两个前段可以分别使用。

* [OrbitCoRows.lean](./OrbitCoRows.lean) 的 `full` 在任意域上的有限维空间工作。输入 `Turn R b` 是每步更新 $u_{i+1}=u_i+R_i u_i$ 的完整末式 $u_n=b u_0$，`Simple R` 仅指 $1+R_i$ 无非零真共同不变子空间。另要求 $a\ne0,1$ 与 $ab\ne1$。输出是这些真正的列更新在各 $\operatorname{im}(R_i)$ 的直和上作用且无非零真共同不变子空间。对 502 取 $b=a$，对 508 取 $b=1$。
* [OrbitCoRays.lean](./OrbitCoRays.lean) 的 `raySpecial` 适用于特征零底域、有限维空间。若所给算子空间 $L$ 括号封闭且含非标量，并且所有指定非实型复反射中保持 $L$ 的那些在原空间上共同不可约，则 $L$ 包含无迹算子的全空间。反射需至少一份。形式条件是 $a\ne a^{-1}$，以 $p(e)=1$ 和 $x\mapsto x+(a-1)p(x)e$ 表示，要求双向共轭都保留 $L$。应用时 $a$ 是非实单位根。未要求事先给 $L$ 不可约或约化。

总入口将两个部分直接接上。以 $R_i(x)=q_i(x)v_i$，给定 $v_i\ne0,\ q_i(v_i)=0$ 且 $q_i$ 可取值一，$b=1$，$n\ge1$ 通过 `seed : Fin n` 输入。[OrbitCoMark.lean](./OrbitCoMark.lean) 的 `mark` 明写反射轴列，`commute` 在真实坐标中确认反射等于第一部分的矩阵。$L$ 在标量列空间上，要求由这些指定矩阵的双向共轭保持，含非标量且对括号封闭。结论是 $\ker(\mathrm{tr})\subseteq L$。在 508 的连接处，证明几何单值确为这些矩阵、源系统不可约、满周转、几何李代数满足上述假设以及从李代数恢复连通群均由手证承担。未形式化任何代数循环的存在性。

## 本地检查

[orbitco-replay.py](./orbitco-replay.py) 可按下列方式运行，参数换成锁定版本的 Lake packages 目录，详见脚本前部的九枚版本。

```text
python -B orbitco-replay.py --packages PATH/TO/.lake/packages
```

本轮在独立临时目录重建十三份本地模块，Lean 4.37.1，用 `--trust=0 -j1 -M 3200 -DwarningAsError=true`。mathlib 版本为 `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`，依赖库调用已有产物。未重编整个 mathlib。检查结果如下。

* [OrbitCoAudit.lean](./OrbitCoAudit.lean) 的六十九个声明均通过审计，仅允许 `propext`、`Classical.choice`、`Quot.sound`。
* [ORBITCO-PATHS.txt](./ORBITCO-PATHS.txt) 独立读取证明项。三十九条本地定理中，主结论到其余三十八条均有实际依赖路径。
* 十三模块的 `leanchecker --verbose` 与另一次 `leanchecker --verbose --fresh OrbitCoAudit` 均通过。回放前后本地产物指纹未变。已将 [ORBITCO-VERIFIED.txt](./ORBITCO-VERIFIED.txt) 的十三个模块与一份只读检查器 SHA256 对原文件另核一次。

上述检查是 514 所列线性环节的端到端核验。它不覆盖 510–513 的几何退化及带支撑论证，也未把 K3 体积或一般霍奇猜想当作已解决。
