# 固定生成宽度以后，几何实现的次数仍精确取遍无穷多层

在[第 202 份](./202-dense-two-widths.zh.md)选定的同一族中，固定 $2e+1$ 个很一般点，余下 $e-1$ 个分支点自由，$e\ge4$。每个参数的所有自幂都有代数实现。只看宽度为 $4e-4$ 的高宽度参数。记 $d(t)$ 为换层等变的固定椭圆来源的最小次数。

* [204](./204-exact-denominator.zh.md)、[205](./205-effective-price.zh.md) 将 $d(t)$ 识别为原簇上投影类的精确整分母及端同态整阶指数的平方根，并给任意有效曲线实现走出换层图的双次数下界。
* [206](./206-all-elliptic-maps.zh.md)、[207](./207-minimal-count.zh.md) 给所有实际映射的分歧表与最低代价的精确计数。[208](./208-positive-norms.zh.md)、[209](./209-every-minimum.zh.md) 证明 $d(t)$ 真正取遍 $e,e+1,e+2,\ldots$，每层有限且非空。
* [210](./210-eisenstein-plane.zh.md)、[211](./211-marked-distance.zh.md) 甚至在**每个非空解析开部**取遍所有充分大整数。若同时标记平坦方向，趋近任一已给高宽度点的最小距离由最近 Eisenstein 范数控制，有双侧界。
* [212](./212-counting.zh.md)、[213](./213-density-form.zh.md) 给出局部本原向量计数和顶陈形式密度。
* [214](./214-cusp-matrix.zh.md)、[215](./215-tail.zh.md)、[216](./216-global-count.zh.md) 控制所有边界区域，得到全局分布律。[217](./217-all-jumps.zh.md)、[218](./218-sheared-error.zh.md) 进一步将误差改进到
$$
     \#\{t:d(t)\le D\}=\mu(B)D^{3e-2}
                  +O\left(D^{3e-5/2}(1+\log D)^e\right),
                    \qquad 0<\mu(B)<\infty.
$$
这里按有序参数计数，不按单独映射计数。全局分布与局部距离均不涉及未给代数实现的任意霍奇类。除[第 219 份](./219-reach-lean.zh.md)列出的有限 Lean 引理外，几何、周期及格点分析都是手证。
