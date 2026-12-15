# MF-25　由无界原参数到有限折面

接续 [e8876d9](../GLOBAL-MF-15/PROOF-LEDGER.md)。主断点见[两张有效横截折面](WEDGE.md)。

* [零速度](../SWITCH-ZERO-15/README.md)及[复核](../SWITCH-ZERO-15/AUDIT.md)。五张延拓图及三类余下层各自进行余法向检验。一般三维异速换标片不能靠零速度标记支撑。
* [正速度](README.md)及[复核](AUDIT.md)。在三张图的 160、160、156 次商环中一次检验全部临界参数，再用六张交叉图排除其余旗。
* [有限图补充](../SWITCH-ZERO-15/EXTRA.md)及[横截定理](TRANSVERSE.md)。一般换标点附近原参数一致有界，所有标记来自有限普通折点。不同轨道两两横截。[局部证明](WEDGE.md) 选出恰好两张决定附近补集的折面。

2026 年 12 月 15 日实际运行，开启断言，Python 3.12、python-flint 0.9.0、SymPy 及 NumPy。从本目录运行

~~~text
python -B pencil.py
python -B ../SWITCH-ZERO-15/verify_jets.py
python -B ../SWITCH-ZERO-15/verify.py
python -B ../SWITCH-ZERO-15/extra.py
python -B transverse.py
~~~

全部通过。两张 P 图的首个消元次数为 6、5。正速度三图的结式余式常数分别为 17813、42682、37456。横截定理中两个投影结式次数 4702、4726，余因子次数 2390，整线临界部分的共同投影上界为 326。脚本只核验正文指定的有限代数，分层、维数、实邻域、定向交数等使用经典证明。没有新增 Lean 结论。

**下一步。** 需排除这些横截折面真的围出内部缺腔，或找出一个被三图同时遗漏的开集。当前结论没有把两张有效折面当成全部原像，也没有把 A 的缺腔当作联合缺腔。
