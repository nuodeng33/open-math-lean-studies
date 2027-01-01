# 二等源反演的仿射核验

Lean 4.37.1 独立局部包。证明任意特征零域中的坐标公式。适用于 [分支配对六](../branch-VI.zh.md) 与 [分支配对八](../branch-VIII.zh.md)。

入口 [RootFibre.quartic_twist](./RootFibreMain.lean) 对任意 $m$、非零 $t$、参数 $a,c,l$ 及满足 $i^2=-1/2$ 的 $i$，取
\[
       D=t(t^2-lt+1),\quad A=Da,\quad B=D^2(a^2/8+c).
\]
在 $y^2=x(x^2+Ax+B),\ xy\ne0$ 上用
\[
       r=i/t^{m+2},\quad
       X=r^2(x^2+Ax+B)/x,\qquad
       Y=r^3 y (x^2-B)/x^2 .
\]
证明所得点满足以 $t^{-1}$ 及反演后的 $a/t^{2m},-c/t^{4m}$ 给出的同型方程，$X\ne0$，且用相反方向的系数再做一次后，所得两坐标精确等于负二倍点的仿射切线公式，并验证所得点满足原方程。

未扭曲入口 [RootFibre.twice_of_turn](./RootFibreTwice.lean) 直接用非零标量 $z$ 及 $r=i/z$ 验上述结论。中间等式见 [Base](./RootFibreBase.lean)、[Tangent](./RootFibreTangent.lean)、[Second](./RootFibreSecond.lean)、[Scale](./RootFibreScale.lean)。

[重放脚本](./verify.py) 需要传入 --packages，指向含固定版本 mathlib 及依赖的包目录。脚本使用本目录工具链，核对各依赖的 Git 提交。七模块在独立临时目录以 --trust=0 -j1 -DwarningAsError=true 重编，27 个声明的公理集均包含于 propext、Classical.choice、Quot.sound。15 条定理中，其余 14 条都由总入口经 [实际证明路径检查](./PATHS.txt) 检出。逐模块重放和 leanchecker --fresh RootFibreAudit 已通过，[核验记录](./AUDIT.txt) 已保留。

本包验证的是一般参数下的有理函数和坐标恒等式，使用给定的切线公式。未构造射影曲线、群律、光滑解消、反常层、单值群或霍奇类，也未断言整个几何证明已形式化。
