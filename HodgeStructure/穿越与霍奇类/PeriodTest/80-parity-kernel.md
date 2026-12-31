# 二十槽整配对的三个独立内核检验

[五个 Lean 模块](./ParityCup/PCAudit.lean)核验第 74、78 页中的以下代数内容。没有导入未完成的几何声明。下面的输入须由手证给出。

* [PCIncidence](./ParityCup/PCIncidence.lean) 取任意槽数 $n$、选取数 $r$。行和列分别按两枚 $r$ 元子集标号，列使用补集。若固定行列发生槽重复，每个收缩输入是一份整加法泛函，要求或在 $h$ 为零，或在 $h-2u$ 为零。若槽不重复，假设原始检验在标签也不重复时给奇，在标签重复时给偶。推得整矩阵模二为单位阵，整行列式为奇。
* [PCRank](./ParityCup/PCRank.lean) 和 [PCTop](./ParityCup/PCTop.lean) 从这些整表得到有理线性无关。将秩与选取数的公式代入 $n=20$，在同一条 twenty 的证明内得到中间一项下界 $34\,134\,779\,536$、总和下界 $137\,846\,528\,820$。没有把有限域秩误用为整个底空间的有理秩，要求所给整表确是这些有理向量的配对。
* [PCTop](./ParityCup/PCTop.lean) 的 frobenius_image 证明一旦两个商环的总读数相同，且第二份配对完美，第一份除以配对根基后就与第二份同构。应用到两份外代数的等次积时，需要先用手证核对生成性、式 (2) 及配对完美性。没有在 Lean 中把整个射影簇和它的外积同调环建出来。
* [PCOmission](./ParityCup/PCOmission.lean) 从任意二槽的混合测试和整关系空间对除二饱和，证明只要缺少一个位置，关系就恒为零。用绝对值严格下降，未将有限层模二消失直接说成整为零。

[审计结果](./ParityCup/AUDIT.txt)包含五模块哈希，二十三项声明仅用标准三公理，二十条实际证明依赖路径全部检出，Lean 4.37.1 的 --trust=0 独立编译、局部逐模块回放和 leanchecker --fresh PCAudit 都已通过。

可在 ParityCup 目录按[脚本](./ParityCup/verify.py)重放。

~~~text
python verify.py --packages PATH_TO_LAKE_PACKAGES
~~~
