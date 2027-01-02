# 两组混合列与平凡块消去的 Lean 检查

[第 616 页](./616-pole-switch.zh.md)第二节的代数部分用 [CoframeProof](./CoframeProof/CoframeMain.lean) 证明，入口为 $\,\mathrm{Coframe.cancel}$。取任一交换环 $R$、任意两个 $R$ 模 $E,F$，给定 $S:E\oplus R^b\simeq F\oplus R^b$。令 $e_i$ 为靶的标准末列，$s_i$ 为源标准末列的像。

* [CoframeStep](./CoframeProof/CoframeStep.lean) 的 Mixed 给两套混合表之一的逐步左逆。第 $j$ 步（从零开始），$z_0,\ldots,z_j$ 读至第 $0,\ldots,j$ 位，$u_j,\ldots,u_{b-1}$ 读至第 $j+1,\ldots,b$ 位，$u$ 取 $s$ 或 $e$。
* [CoframeFlip](./CoframeProof/CoframeFlip.lean) 用后一个读数减前一个，在任一特征下以秩一公式实现交换与回转。CoframeStep 再证它只将前缀延长一格。
* [CoframePass](./CoframeProof/CoframePass.lean) 累积全部列。若费用在恒等处为零、对取逆不变、复合次可加，且每次交换费用至多 $k$，则取到一枚 $U$ 把 $s_i$ 全送到 $e_i$，费用至多 $2bk$。使用自然数费用，可取有界自同构及其逆的最大正对数向上取整；若在全体自同构上定义，可将此费用截在一个足够大的定值，无界时也取此值，并使截断大于所证上界。
* [CoframeDrop](./CoframeProof/CoframeDrop.lean) 证明固定所有末列便逐点固定末份直和项，取商后是真同构。CoframeMain 同时给出正反两份左上角的公式。

这是带混合左逆输入的交换环计价结论，允许环有零因子。未将第 610 或 616 页的全纯左逆存在估计、解析循环与几何输入形式化。

在 Lean 4.37.1 中依 [verify.py](./CoframeProof/verify.py) 固定依赖并以零信任、单线程、警告当错误编译。6 模块、12 项公理审计、11 条证明项路径、逐模块回放和整包全新回放均通过，公理只见标准三项。[日志](./CoframeProof/AUDIT.txt) 的 SHA-256 为 273631edd96ed20a9eb616947b2994b04e79cbac37e0627cc0e5f676ad4292b2。
