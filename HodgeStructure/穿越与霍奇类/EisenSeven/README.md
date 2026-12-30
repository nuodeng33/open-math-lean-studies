# 艾森斯坦 $(5,2)$ 七维簇的独立十三点来源

[手证](./01-十三标记的五二开周期及连通模型.md)使用 $\mu_3\times W(E_8)$，与 [EisenNine](../EisenNine/README.md) 的稳定化来源不同。所得修正体积结论已包含于更高维稳定化范围，此处保留独立的分歧、交数与属 761 连通实现。全部单七维簇与椭圆的混合幂范围见 [EisenNine 03](../EisenNine/03-全部相容幂与额外自同态.md)。

保留同级 GaussianSeven 目录的 [数据表及其许可](../GaussianSeven/SOURCES.md)。执行

~~~text
python -B integer.py
python -B finite.py
~~~

第一份脚本只需标准库，第二份需要 NumPy。[CHECK](./CHECK.txt) 有一次复核结果。此处没有独立构造外部特征表，几何没有端到端形式化。
