# 艾森斯坦 $(6,2)$ 八维簇的直接十二维来源

[几何](./01-三枚扭转与强制新方向.md) 与 [数值及逐元组证明](./02-四十个超平面与逐点稳定子.md)。所用有限群为 $W(E_8)\times\mu_3$，其中三项带同一扭转。直接群表计算与 Möbius 扣除给出正交数 $145260500$。结论的覆盖范围包含于 [EisenNine](../EisenNine/README.md) 的低维稳定化结果。保留此份独立来源和交数，不主张比九维来源有更广的覆盖范围。

保留同级 [GaussianSeven](../GaussianSeven/SOURCES.md) 及 [EisenSeven](../EisenSeven/README.md)，在本目录执行

~~~text
python -B combine.py
~~~

已附整数类积表 flatinputs.json。若要从根重建该文件，可先执行 python -B subgroups.py，它会写回本目录同名文件。各次核验见 [CHECK](./CHECK.txt)。程序只需 Python 标准库。依赖外部有限资料和交理论，只有一套完整递推求值，未做端到端 Lean 形式化。
