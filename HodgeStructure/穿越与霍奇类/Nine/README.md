# 九向构造的 Lean 核验与后续证明

范围见[第 617 份](../617-核验九向构造的正流与分离系数.md)。本目录已有有限计算的 Lean 证明。第 611–616、618 份中的几何构造、周期变形、代数对应和算术归约仍是手证。以下复算以 [c9746fa0](https://github.com/nuodeng33/open-math-lean-studies/commit/c9746fa06e61a48ea9a40243a2291cd3a75d386b) 为基线，属于 AI 辅助交叉检查，未经过外部同行评审。

## 先接到已有的证明

在 [NineMark.lean](./NineMark.lean) 中，`NineTable.nonzeroProbe` 已从四个前提推出 `signal v a b c = 33792`。[第 614 份](../614-三十二个实坐标上的旋量作用与非零检出.md)里的 z 是归一化的四次类。下表按从零开始的递增指标取其系数。

| 参数 | 指标 | 两套算法的核对值 | 需要从实际外代数展开证明的前提 |
|---|---|---:|---|
| v | 20, 21, 22, 23 | −33792 | hv，纯 Y₁ 体积项满足 `4 * 2^10 * v = aggregate probe * 4^4` |
| a | 8, 9, 22, 23 | 0 | ha，若非零则 `respects [8,9] [22,23]` |
| b | 9, 11, 21, 23 | 0 | hb，若非零则 `respects [9,11] [21,23]` |
| c | 9, 10, 21, 22 | 0 | hc，若非零则 `respects [9,10] [21,22]` |

建议按以下顺序补齐。

1. 定义由左右点行、指数核与取 t 顶次系数得到的四次表。固定外积换位号、X 与 Y 的次序和归一化。上面的四个数只用于回归测试。
2. 对任一非零单项证明四个槽的 X 次数减配对 Y 次数相等。点行每槽出现一次，核只添配对字母，积分每槽去掉四个 t。将结论实例化为 ha、hb、hc。已有 `blocked` 和 `excludes` 可用。
3. 证明纯 Y₁ 项只能来自三条点行及四个补足因子，重排后为四阶行列式的四次方。这给 hv。[NineProbe.lean](./NineProbe.lean) 的 `unitProbe` 已算出子式和的归一化值。
4. 用 [NineSpin.lean](./NineSpin.lean) 的 `fourMoves` 证明实际 DJ 导子在 (9, 21, 22, 23) 处的系数等于 `signal v a b c`，再用 `nonzeroProbe`。另行证明八个共同生成元杀掉整张 z。分离读数本身不蕴含共同不变性。

几何方面还要证明这些输入确实来自所构造的稳定丛。[复核笔记](./Review/REVIEW.md)给出了两层等源的分支数、独立的秩与斜率计算、几何条件和特殊周期论证的检查范围。

## 复跑

在本目录执行，Python 3.10 以上只需标准库，保留断言。Lean 使用 4.37.1，依赖修订见 [verify.py](./verify.py)。依赖目录不同可向该脚本传入 `--packages`。

```sh
python3 verify.py
python3 -B Review/independent.py
python3 -B Review/crosscheck.py
```

[独立脚本](./Review/independent.py)不读取项目表格。[比对脚本](./Review/crosscheck.py)另外导入原脚本，逐项比较 z 的 512 个非零系数，并读取 Lean 源码中的 64 个度数和 288 列带号置换。它只解析当前字面表的写法，不会调用内核。要将非零四次项按字典序导出用于调试，可单独执行以下命令。诊断信息写到标准错误。

```sh
python3 -B Review/crosscheck.py --tsv > z-reference.tsv
```

[Linux 重放日志](./Review/lean-replay.txt)记录了十个模块、43 项指定声明、41 条证明依赖路径以及空环境重放。[独立计算输出](./Review/independent.txt)和[原算法输出](./Review/upstream.txt)用于核对。Python 数据与日志不参与 Lean 证明。

[源码 SHA-256](./Review/source-sha256.txt)的路径相对于上一级笔记目录。在本目录用 GNU coreutils 复核基线时执行 `(cd .. && sha256sum -c Nine/Review/source-sha256.txt)`。后续源码变动会改变校验值。
