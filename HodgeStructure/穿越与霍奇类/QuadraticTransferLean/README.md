# 四点曲面的坐标、层状整数配平和有限分类 · Lean 4.37.1

本包对应[真实二次变换](../QuadraticTransfer/README.md)和[奇素数幂取向分类](../OddCross/README.md)中的若干独立端点。Lean 代码不导入其他研究包，使用固定的 mathlib 环境。

## 证明范围

1. [Coordinates](./PairedEndpoints/Coordinates.lean) 证明两个变量分解、换支、逆坐标及 $z/(z-1)$ 的分支点交换恒等式。使用任意特征零域，分母条件逐条列出。
2. [Balance](./PairedEndpoints/Balance.lean) 证明对任意有限的有序层状集合族，只要每个叶子覆盖偶数次，按在前的包含者个数定号，就可用同一组整数符号对所有叶子配平。允许集合重复和空集。weighted 同时适用于任意整数读数。
3. [Short](./PairedEndpoints/Short.lean) 证明按整除排序的任意模数的同余类具有所用包含关系，给出改号后的整数转换和五项界。若每个整数读数绝对值严格小于 $M$，与叶子和至正负相等，且总和被 $4M$ 整除，至多五项时总和必为零。公式用于 $B_h$ 时取 $M=h$，每个读数乘 $2h$ 清分母。这里只将已给出的逐叶偶重及读数分解作为输入。
4. [Small](./PairedEndpoints/Small.lean) 和 [Orbits](./PairedEndpoints/Orbits.lean) 处理手证第六份的低阶剩余。两枚奇数同时移半模数后，统一乘第一枚奇数的逆，将表写成 $(1,b,2c,2d)$ 和 $(1+n/2,b+n/2,2k,2l)$。总和条件确定 $d,l$，各自取偶数端点的非降次序。内核逐项检查 $n=8,16,32,64$ 全部输入。small_iff 给出准确剩余三元组，classify_short 再逐一验证共同奇数倍率及换序后的三份目标代表。目标表元素各异，agrees 验证四个数各出现一次。低阶程序没有调用 Python 的枚举结果。
5. [Period](./PairedEndpoints/Period.lean) 证明指定两嵌入局部次数无法因分别乘两侧局部次数而吻合。入口 high_two、low_two、high_three、low_three 与 high_five 使用手证给出的局部次数表达式。周期映射的来源及这些表达式的几何证明仍在正文。
6. [Third](./PairedEndpoints/Third.lean) 从整数取余给出双倍模数与三倍角恒等式。third_conversion 对所有 $q>0$、奇数 $t$ 且 $3\nmid t$，证明 [C 行实际转换](../QuadraticTransfer/09-三次幂的一族歧义也有代数实现.md)所需的完整带号函数相同。reading 是 $2mB_m$。

## 复核

命令为 `python verify.py --packages <.lake/packages 的路径>`。脚本钉住 Lean 和 mathlib 版本及外部依赖提交，在全新临时目录零信任编译三类算术与坐标证明，检查本包声明的公理和指定证明项依赖路径，再执行本包重放与 `leanchecker --fresh`。PATHS.txt 为单独运行的只读观察器。核验输出存放于 AUDIT.txt。

这些是独立核查的数学环节。不能由这些 Lean 端点单独宣称所有高层分类、曲面商、Hodge 群或一般霍奇猜想已完成形式化。
