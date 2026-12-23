# 复核记录

本记录区分 Lean 的核验范围、数学审读和有限算术测试。没有向第三方提交论文或申请认证。

## 版本与隔离

- 工作分支从 `672fbd9bd4749a4c46a0e2e7419a63cb2ad3377a` 分出。基线的 `SignBudget` 树为 `aad046035dd2e8bbbf5157b28c41a374df4775e0`。
- `SignBudget/Lean` 含 101 个库文件、一个入口及独立的 `Audit.lean`。原工程先单独运行 `check.py`，然后作为本项目的本地依赖再次核验。
- P0 和 P1 来自 [固定上游提交](https://github.com/nuodeng33/open-math-lean-studies/tree/33b417a6821d34a284b3c8b116e5612eaff7d356/StructureCompetition/Lean)。通过 Lake 的 Git 子目录依赖导入。没有修改上游定理或复制同名声明。
- 使用 Linux x86-64 上的 Lean 4.37.1 和本地已缓存的依赖。Mathlib 固定在 `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。桥接库在没有本项目构建产物的新目录中构建。

## 核验方式

在仓库的 `SignCompetition/Lean` 下运行 `python3 -u verify.py`。脚本核对基线的 SHA-256、Git 依赖版本和模块导入闭包。库的 [Lake 配置](Lean/lakefile.toml) 将 `--trust=0` 与 `-DwarningAsError=true` 传入桥接库编译，两个审计消费者也使用这两个选项。

| 对象 | 核验内容 |
|---|---|
| MF-01 | 原库 101 个文件与入口，原审计的 125 项公开声明 |
| StructureCompetition | 导入闭包的 69 个模块。范围限于此次桥接用到的模块 |
| SignCompetition | 30 个库文件与入口，49 项具名公理查询，32 条证明依赖 |
| 独立消费者 | 读取全部 31 个桥接模块的声明表，逐个检查 564 个常量，含 473 个定理常量 |

49 项桥接查询和 125 项原始查询的公理集合均为 `propext`、`Classical.choice`、`Quot.sound`。逐声明审计允许它们的子集。计数含编译器产生的辅助常量，不代表独立数学结果的数量。

最后用 `leanchecker` 逐模块对已导入的环境进行内核回放。实际回放通过 31 个桥接模块、69 个 StructureCompetition 模块和 102 个 MF-01 模块，合计 202 个。脚本用模块名核对实际清单。详见[本地输出](checks/replay.txt)，文件 SHA-256 为 `11ac91412a69f189b906809cc67e805d90f1328c325fb62efdb6a44aba9691ee`。`Audit.lean` 的检查命令与库分离，没有用审计程序来构造数学证明。

## 证明依赖

[Audit.lean](Lean/Audit.lean) 检查编译后的证明项。它从入口定理开始，跟踪证明体引用的常量，沿桥接库和 StructureCompetition 继续搜索，到达指定依赖才通过。这补充了公理检查，能够识别只导入文件却没有调用定理的情形。下面列出部分依赖路径的起点和终点。完整清单以机器记录为准。

| 桥接定理 | 检查到的上游定理 |
|---|---|
| `complete_menu` | `tendsto_W_atTop`、`Stretch.expand_fits`、`MF01.optimal_eq` |
| `no_intrinsic_advantage` | `theorem1_strict_advantage_iff`、`SemiGeometry.dense_robust` |
| `all_minima` | `SemiGeometry.simultaneous_minimum`、`universal_attains` |
| `Routes.raw_one_branch` | `SemiGeometry.closed_cover`、`robustComponent_maps_into_stableCore`、三条准备路线和共同尾段 |
| `Four.robust_all_gaps` | `component_surj_of_connected_fibers`、`universal_component_lift_robust`、`subset_stableCore_of_isOpenMap`、原编译器的完备性 |
| `Zero.artificial_no_common_optimum` | `deadzoneMap_loci`、零门精确误差 |

## 独立审读

使用未继承推导过程的独立模型会话阅读源文件。审读关注反例和量词，没有把模型审读当作外部同行评审。

1. 初次审读指出四门与三种准备路线的有效预算不相交。随后加入一般预算的半代数覆盖和三条路线的严格余量定理，直接证明 `one_branch` 和 `common_witness`。
2. 对一般坐标证明的独立检查覆盖了从第五门起的商与余项、两个向量的线性独立条件、例外集的余维以及四门的次数退化边界。审读没有找到推翻主结论的反例。正文现已区分四门的完整分类与一般预算的逐点误差等式。
3. 对一般预算 Lean 代码的复核区分了所有连续满射和连续半代数满射，也区分了固定尾段长度和随预算变化的精度规则。代码中的上层稳健分量非空条件已在说明中标明。
4. 最后审读核对了零门例子、三个公式赢家、P1 最小值和四门的量词。证明笔记已明确任意权重族上的下确界可能不取到、零间隙时全模型取到一而任意子族只保证下界一，以及三条路线的可用性按并集判断。

## 精确算术抽查

[check_coordinates.py](check_coordinates.py) 使用 Python 标准库的有理数和确定性初始值，在 2 到 8 门各生成 8 个原始电路。从最终输出反推每个单首项平方根和余项，核对旧空间、重构和第四门判别式。从第五门起检查多项式带余除法、投影后的方程和独立时恢复的半差。

```text
PASS 56 raw circuits from 2 to 8 products {'four': 40, 'upper': 80, 'independent': 62, 'dependent': 18}
```

样本不能证明例外集余维、路径连通性或所有预算的逐点命题。一般预算的这部分见 [GENERAL.md](GENERAL.md)。
