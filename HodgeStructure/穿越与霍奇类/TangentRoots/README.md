# 正负根如何生成全部偶迹读数

这份 Lean 验证覆盖 [50](../HodgeTwo/50-anisotropic-plane.md) 第二节的生成命题及第三节的迹修正。假设和结论都写在整群上，不预设局部化后已经张满。

设 V 是有限生成阿贝尔群，$b:V^2\to\mathbb Z$ 和 $s:V^2\to A$ 是对称双线性映射，U 是阿贝尔群 A 的子群。称 x 活跃，若有一枚 y 使 $b(x,y)$ 为奇数。[RootLift](./RootLift.lean) 的 `TangentRoots.Supported` 要求存在活跃方向，并给定以下两类输入。

* 有一枚 w 满足 $b(w,w)=2$，且 $5s(w,w)\in U$。
* 每个活跃 x 都有 $d=x+2u$，满足 $b(d,d)=-2$，其正交空间含正平方向量。对每一枚与 d 正交的正平方 y，均有 $3s(d,y)\in U$。

将整线性组合 $L=\sum_i k_i x_i y_i$ 写成三元组列表。记 $b(L)=\sum_i k_i b(x_i,y_i)$，同样记 $s(L)$。`Supported.odd_multiple` 证明若 $b(L)$ 偶，则存在奇整数 k 使 $k\,s(L)\in U$。

更具体地，若
\[
           b(u,f)=-2a,\qquad
           2a\mid z b(u,u)+b(u,H)+b(L)+10c ,
\]
则 `Supported.realize` 给出整数 t 和奇整数 k，使
\[
      A'=zu^2+uH+tuf+L,\qquad
      b(A')=-10(c+a^2z),\qquad k\,s(A')\in U.
\]

在 50 中，V 是扩展代数格 M，b 是交型，$s(x,y)=\pi(xy)$，U 是 $\mathcal V_X$ 下的同扭整代数像，$2a$ 是移位周期。根的整提升、拉格朗日曲面的构造、几何核的作用及与整霍奇群的比对仍为手证。

## 证明和核验

在 U 的奇数饱和商内工作。[RootIncidence](./RootIncidence.lean) 借助同时具有奇配对的第三向量，把一枚活跃方向上的零传给全部根。[RootLattice](./RootLattice.lean) 在有限生成像上使用 Nakayama 引理，将全部正交测试压缩到只依赖迹的映射。[RootTrace](./RootTrace.lean) 把正平方测试扩至整个正交空间，再用正根杀掉偶迹。[RootLift](./RootLift.lean) 处理整数列表和迹修正。

在本目录运行 `python run.py`。默认的依赖目录为相邻的 `Lean/.lake/packages`，可用 `--packages` 指定。脚本核对依赖版本，将本地五个模块复制到空临时目录，用 Lean 4.37.1 单线程、信任级别零并将警告视为错误重新编译。检查 [35 项声明](./RootAudit.lean) 的公理和 [21 条实际证明引用路径](./ProofPaths.txt)，调用 leanchecker 逐模块回放并用 `--fresh` 回放总入口。[核验记录](./AUDIT.txt) 含源文件摘要。路径检查器单独运行，未被任何证明导入。
