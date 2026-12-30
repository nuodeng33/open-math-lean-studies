# 乘积铅笔交替消失关系的 Lean 核验范围

对应[直接手证](../693-三十槽曲面乘积的非零有理读数.md)第 2、3 节的有限线性代数。适用于任意有限标签数，包含二次极化 K3 属二铅笔的三十标签情形。该包不依赖 [NormLean](../NormLean/README.md)。

## 总端点

[Punctual.product_relation](./PunctualProduct.lean) 的结论为
$$
         M_0\Delta=0,\qquad \Delta(e)=1.
$$
$M_0$ 的列表示指定乘积值处的各局部消失球在同一参考纤维中的像。$e$ 是恒等排序，$\Delta(a)$ 对互异字为相应排列号，对重复字取零。第二个结论保证系数向量非零。允许列相关或为零，也允许目标乘积值上存在其他碰撞。

* 有限类型 $N$ 同时标记原始临界值和位置。$s:N\to G$ 中的 $G$ 为交换幺半群。非目标值 $t_r\ne\prod_j s_j$ 的各节点有标签字 $a:N\to N$ 满足 $\prod_j s_{a(j)}=t_r$。Lean 对每个 $r$ 允许不同的节点类型、列矩阵和标签表。指定值处只需标签表含恒等字，因而可处理比完整节点表更少的列。
* 在线性空间 $H=F^I$ 上给出 $J$ 满射，$F$ 是线性有序域（可取有理数），各内点变换满足 $T-1=cMM^\top J$。在目标值处 $c\ne0$。指定轨道空间 $i:U\hookrightarrow H$ 受这些变换保持，限制记 $S$。设 $M_0\Delta\in i(U)$。要求 $i(U)$ 有对目标 $T_0$ 不变的补空间。
* 对任何 $x\in U$，令 $f=M^\top J i(x)$。若 $b=a\circ\sigma$ 为两字的关系，输入配对相容式
$$
         (\operatorname{sgn}\sigma)^{d+1}
         \left((\operatorname{sgn}\sigma)^d f(b)\right)=f(a).
$$
这里的 $d$ 是各 Morse 块维数。无需令任一紧化本身承受全部置换的作用。
* 端点在 $U$ 上给出幺幂 $A,B$，任意共同不变子空间有共同不变补空间。给两个非目标值的有限有序表 $r_1,\ldots,r_m$ 和 $q_1,\ldots,q_l$，原始乘积关系为
$$
               A S_{r_1}\cdots S_{r_m} S_0 S_{q_1}\cdots S_{q_l}=B .
$$
没有把其他内点变换平凡、目标秩至多一、端点平凡或消失关系作为输入。

## 证明如何连接

| 位置 | 机器证明内容 |
|---|---|
| [PunctualWords](./PunctualWords.lean) | 两种置换号相乘只留普通变号。重复字用一对相等位置互换，其值为零。互异字由恒等字确定。 |
| [PunctualProduct](./PunctualProduct.lean) | 不同乘积值只含重复字，各自的 $S_r=1$，可从原有序积中删掉。 |
| [PunctualEnd](./PunctualEnd.lean) | 由配对向量落在 $\Delta$ 的直线推出 $\mathrm{rank}(B-A)\le1$。 |
| [PunctualPair](./PunctualPair.lean) | 在任意域上令 $a=A-1,b=B-1$。秩一差逼出 $\operatorname{im} b\subset\operatorname{im} a$ 或 $\ker b\subset\ker a$。前者劈开 $\operatorname{im}a$，后者劈开 $\ker b$，分别用幂零性推出 $a=b=0$。由此 $S_0=1$。对于有不变补空间的逐点固定空间，证明其与 $\operatorname{im}(T_0-1)$ 交零。 |
| [PunctualGram](./PunctualGram.lean) | 用有序域的 Gram 秩定理得到 $\operatorname{im} M_0=\operatorname{im}(c_0 M_0M_0^\top J)$，故已在 $i(U)$ 的 $M_0\Delta$ 必为零。 |
| [PunctualAudit](./PunctualAudit.lean) | 逐项公理输出，不参与证明。 |

从光滑射影族得到配对、端点幺幂、Picard–Lefschetz 公式、Deligne 半单性及其在 $U$ 上的应用仍属外部几何输入。由消失关系作 Mayer–Vietoris 提升和取得有理霍奇类也仍为手证。这个有限线性端点没有断言霍奇类已由代数循环实现。

## 复核命令

使用 Lean 4.37.1。先准备与 [verify.py](./verify.py) 中提交相符且已编译好的 Lake 依赖，然后在本目录运行

```powershell
python verify.py --packages '../../Lean/.lake/packages'
```

脚本在新建空目录编译六个模块，参数 `--trust=0 -j1 -DwarningAsError=true`。检查 32 项声明的公理不超出 `propext`、`Classical.choice`、`Quot.sound`。只读[观察器](./PATHS.txt)追踪总端点到其他 26 条定理的实际证明路径。最后分别运行本地模块回放和 `leanchecker --fresh PunctualAudit` 依赖回放。完整核验记录见 [AUDIT.txt](./AUDIT.txt)。
