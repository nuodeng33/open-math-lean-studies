# 第三章有序 B 的交换铅笔复核进度

**独立路线尚未算出总奇偶。** 这里沿用保留 27 个活动标号的有序图。研究稿 [B-EXCHANGE.md](https://github.com/nuodeng33/open-math-lean-studies/blob/084c682fdabdd61b3dacb44b6bfecb195a22f322/MultiplicationBudget/general-degree/B-EXCHANGE.md) 在 084c682f 和 ed51ebb7 两个提交中同为 Git 对象 `b64e29f25937b40516bbcf8dcd0183e4ef039659`。从零端局部计数推不出有序次数为奇。另一路[两次反射的复核](../ReviewB/README.zh.md)支持偶数。本页的证据单独记账。

## 两端分开计数

|范围|已核算的量|使用限制|
|---|---|---|
|零端，式 (17) 两个开族|[921 与 1050](FIXED.zh.md) 个简单点，合计 1971。另有[独立复核](../FibersB/EXCHANGE_FIXED_REVIEW.zh.md)|[有界部分](BOUNDED_ZERO.zh.md)、[常数极点](SMALL_Q.zh.md)与 [q 极点](LARGE_Q.zh.md)给出有界八次因子情形的排除论证。排除仍依赖书面赋值论证。|
|零端，八次因子发散|[指定最大尺度的 112 个点](../FibersB/ESCAPE_C6.zh.md)，每点铅笔阶数为三|须保留该页式 (1) 后各项尺度限制。[其他尺度](../FibersB/ESCAPE_REMAINING.zh.md)尚待穷尽。|
|原端，式 (16)|[至少 11870 个简单点](SWEEP.zh.md)，给出至少 35610 的阶数贡献|商环内 27 个原式及其雅可比已检验。未证上界，也未穷尽该端其他逃逸。|
|反射局部图|[反射纤维](../FibersB/FIBERS.zh.md)与[仿射对称](../FibersB/AFFINE_TWIST.zh.md)|两篇只在所列坐标、中心族和非退化条件下使用。|

记 $F$ 为零端除这两组 $1971$ 和 $112$ 个点之外的固定点数，$E$ 为原端全部逃逸的阶数和。接受上述局部论证后，原稿式 (2) 仍给出 $N\equiv 1+F+E\pmod 2$。要靠交换铅笔独立证明原有序复度为偶，尚需证明 $F+E$ 为奇。若只用目前确知的下界替换 $E$，余项奇偶未知。偶度仍允许一般实纤维为空或有正偶数个实点，不能决定 $d(6)$。

## 算术复跑

在本目录运行。复算使用 Python 3.14.4、python-flint 0.9.0、NumPy 2.3.5，不加 `-O`。

```bash
set -eu
for f in verify_fixed verify_sweep bounded_zero small_q large_q; do
  python3 -B "$f.py"
done
cd ../FibersB
for f in verify affine exchange_faces exchange_jacobian escape_c6; do
  python3 -B "$f.py"
done
```

十个入口均返回零。固定点的两张图还直接核对了未消元的行和导数。新加入的 [small_q.py](small_q.py) 检查 (C2) 的投影、(C3)–(C5) 的商余项和 (C6) 的平移不变行列式。这里的程序不核验赋值分区、特征零提升、维数和正规化计数。它们不列入 Lean 已证条数。
