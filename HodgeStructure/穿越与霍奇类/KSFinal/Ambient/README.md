# 同一八维投影的带权恢复

在 32 维表示中标记第九条轴，改变它在四次张量中的权重，始终恢复其余八条轴的迹正交投影。只允许对单个观测算子取一元多项式，并在输入端做一次自伴化。在这个模型中，直接删轴花八次，反号保留只花四次，等权保留则无解。这里的次数一律指多项式次数。

* [数学说明与完整参数表](WEIGHTS.md)
* [唯一最优权重](KSFinalSwitch.lean) 与 [显式公式及分段定理](KSFinalDiagram.lean)
* [有理表上的终点](KSFinalRationalSwitch.lean) 使用实际四次张量 `KSFull.observedQ`，目标就是原来的 `KSFull.omitPos`。
* [核验脚本](verify.py)、[证明依赖的只读检查器](PATHS.txt)、[回放记录](verified.txt)

从本目录运行以下命令。使用 Lean 4.37.1 和脚本列出的依赖版本，依赖包应已有构建产物。

```sh
python -X utf8 verify.py
```

也可用 `--packages` 指定 mathlib 等项目所在的 `.lake/packages`，用 `--table-root` 指定含 `Nine`、`KSFull`、`KSSpectral` 的目录。默认布局是这三个目录与 `KSFinal` 同级，`Power`、`Sharp`、本目录 `Ambient` 在 `KSFinal` 内。

脚本创建空临时目录，按顺序重新编译 157 份源码，其中本目录新增 28 份。每份都用 `--trust=0 -j1 -DwarningAsError=true`。四个分层清单一共审计 644 个声明，允许的公理限于 `propext`、`Classical.choice`、`Quot.sound`。独立观察器核对本层指定的 110 条证明项依赖，再从 `KSFinalAmbientCheck` 运行 `leanchecker --fresh`。计数覆盖这四份清单中的声明，不能解释为逐一列出了所有外部依赖常量。

证明给出实际张量上的有限维代数结果。若可插入标记线的投影、左右乘、其他有理自同态或多次不同观测，一元模型的无解和次数下界均不可直接沿用。几何中四次张量的代数来源、上同调到代数对应的传递，以及外部 K3 对应都须另证。
