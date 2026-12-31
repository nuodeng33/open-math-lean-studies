# 整格核验及一般原簇上的支撑

## 三维循环商的形式化范围

配合[第 69–75 份索引](./INDEX8.zh.md)。[CycProof](./CycProof/CycAudit.lean)有 10 个 Lean 4.37.1 模块、64 条审计声明和 66 条实际证明项及定义依赖路径。已核验的范围为以下有限与抽象整格推理。

* [CycGauge](./CycProof/CycGauge.lean)和[CycLevels](./CycProof/CycLevels.lean)在实际的整数循环行上处理零和、循环差分、差分原像及相邻层。这里为使算式简洁，基底编号采用逆向，乘 $g-1$ 在系数行上是前向差分。$I^{k+1}$ 对应 level $k$。
* [CycTable](./CycProof/CycTable.lean)验证两槽不变量、实际轨道和及卷积的全部层。[CycPair](./CycProof/CycPair.lean)和[CycQuot](./CycProof/CycQuot.lean)在一份曲面和一份曲线上作下降，并建立实际商群同构。
* [CycDual](./CycProof/CycDual.lean)以整数双线性配对、范数像给对偶格的 $N$ 倍、核的正交性和整满射为输入，推出曲面范数核的每个读数都属于 $I^2$。[CycGrid](./CycProof/CycGrid.lean)要求所有坐标共享同一张曲面输入，核验联合下降和整体商群。没有把坐标逐一可达假定为可同时达到。
* [CycTorsion](./CycProof/CycTorsion.lean)允许更大的不分歧群，以泛点上方无挠、整测试饱和、拉回单射及实际提升为输入，识别商群的整个挠部。[CycEnd](./CycProof/CycEnd.lean)合并各配对及合法的几何上下界，最终结论是 AddCommGroup.torsion 的加法群等价。

几何输入包括曲线退化、任意删去集上的角圈、谱序列、幺模格对偶的来源、实际转移和 Bloch–Ogus 同构。这些仍为手证。任意 $q$ 的上下界在几何上依第 72 份，本套 Lean 的主结论只合并到 $q=3$。不将这套抽象整格核验列作几何端到端。

[检查器](./CycProof/verify.py)核对依赖提交，单线程零信任重编，警告即错误，公理清单只容许三个标准公理的子集。[独立依赖检查](./CycProof/CYCPATHS.txt)沿实际证明项和被调用的定义追踪声明，用于检查群同构及结构体中封装的证明是否确实被调用，不由定理模块导入。再进行逐模块回放及 fresh 模式核验，见[记录](./CycProof/AUDIT.txt)。在核验包内可运行

~~~text
python verify.py --packages PATH_TO_PACKAGES
~~~

## 新的手证

* [第 76 份](./76-bockstein-threefold.zh.md)给四维原簇到三维截面的整 Bockstein 上界及实际饱和。加权构造去掉第 75 份循环商实现中的八重数。与同组完整 AJ 方法可以独立核对。
* [第 77 份](./77-cyclic-brauer.zh.md)在三曲线商上由分歧截面和 Picard 格的剩余作用证明 Brauer 群为零，得到无挠 Betti 群及选定模型的全部 Chow 挠部。[第 78 份](./78-complete-chow-sum.zh.md)在单连通三维一般输入上处理全部 Chow 挠部的同维直接和。
* [第 79 份](./79-curve-coniveau.zh.md)给任意原簇乘很一般曲线的全系数、任意支撑余维 Künneth 分解。重标后的 Hilbert 极限保持乘法群作用，正好避免在投影时损失一维。[第 80 份](./80-curve-integral.zh.md)计算所得整霍奇缺口，[第 81 份](./81-curve-saturation.zh.md)计算整不分歧商挠部及 Griffiths 群二次挠部，[第 82 份](./82-curve-chow.zh.md)计算余维二全部 Chow 挠群。[第 83 份](./83-curve-generalized.zh.md)计算广义霍奇问题的各项差距。
* 这些计算在有理问题上仍把原簇的未知方向保留下来。它们没有证明一般有理霍奇猜想。
