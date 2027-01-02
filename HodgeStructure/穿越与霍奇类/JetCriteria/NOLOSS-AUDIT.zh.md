# NoLossProof 核验范围

[640](./640-smooth-all.zh.md) 的整数商和取回公式分离为两步。本目录的 Lean 包覆盖第二步。

**几何输入。** 用 [635](./635-smooth-constant.zh.md) 至 [639](./639-smooth-mark.zh.md) 的射影丛、局部化及射影无序配置紧化，给出带以下条件的表示。它们仍是手证。设 $R$ 在本页改指交换环，例如原簇附乘辅助簇后的整 Chow 环，$B$ 指开盖附乘后的环。两变量按内 $z$、外 $\xi$，有满射
$$
             q:R[z][\xi]\to B,\qquad h^{d+1}=0.
$$
取 $D=2d$，$u=z+h$。$c$ 是 $T_X$ 的陈类序列的一份多项式提升，$v$ 是按乘积递推取的 $T_X-T_X\otimes A^a$ 的虚陈类提升。$q$ 杀掉 $\xi$、$v_1$ 与 $(Da+1)u$。$q$ 的核落在下列生成元张成的理想中。

* 辅助项 $z^{d+1}$、系数项 $\xi$。
* 己处标记及坏根给的 $(Da+1)u$ 与 $v_1,\ldots,v_D$。
* 每枚大余维支撑的多项式 $P$，有一份 $H(z)$，使 $P(z,nH(z))\equiv0\bmod z^{d+1}$ 对所有充分大的自然数 $n$ 成立。

[NoLossSupport](./NoLossProof/NoLossSupport.lean) 的 Lost 用取和与任意倍闭包表达这份理想。外变量的射影丛关系已归系数项，因为常数是秩大于底维的顶陈，模 $z^{d+1}$ 后为零。大余维项的整除假设来自取一般截面后的开避交点，尚未在 Lean 中建立 Chow 论的这个构造。

**核内推导。** [NoLossWindow](./NoLossProof/NoLossWindow.lean) 给加法阿贝尔群上的差分倒推，再将它用于任意交换环的多项式。[NoLossTwist](./NoLossProof/NoLossTwist.lean) 核验陈类卷积在消 $u$ 时正次全零，并由两份相邻系数推出 $u$ 映为零。NoLossSupport 将它们合成全部 Lost 输入在 $(\xi,z)=(0,-h)$ 消失。[NoLossMain](./NoLossProof/NoLossMain.lean) 用 Input 中的几何假设得两份多项式像相同当且仅当上述读数相同，进而构造 $R\simeq B$ 并证明任意 $P$ 之像的逆公式。无无挠条件。

[复核脚本](./NoLossProof/verify.py) 使用本机 Lean 4.37.1、固定依赖、单线程和零信任检查。它在临时目录重建，核对 14 个声明的公理及 13 条从 recover_image 到前件的证明依赖路径，再作局部回放与全新核回放。运行产生的[日志](./NoLossProof/AUDIT.txt)作为范围凭据。这个包不形式化 Hilbert 概形、单值群、最低权或一般霍奇猜想。
