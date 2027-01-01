# 第 553、556 页的两列线性核验

[OrderReadProof](./OrderReadProof/) 只覆盖这两页的线性部分。底域为有理数。几何存在性、反号上同调的维数上界、四次椭圆上的代数对应和霍奇分解仍为手证。

## 两个正式入口

* [OrderRead.price](./OrderReadProof/OrderReadMain.lean) 用两列 $a,b:R\to W$ 及预合成四阶旋转的关系，推出 $k+l=\dim R$，$l\le k$，$k-l$ 为偶数。$k$ 是首列像维数，$l$ 是 $b=0$ 时首列像维数。若前后列的两两交型相同，则指定单列与全体列正交。对沿截面以前的线性实现 $s:T\to V$，只要求 $\ker s$ 在一次旋转下保持，并有一份线性提升使 $p\,s$ 及旋转后的 $p\,s$ 分别给出两列。由此得 $\dim V\ge k+l$ 及 $\dim V\ge2\lceil k/2\rceil$，且另一侧给相同上界时，所选提升给出到 $V$ 的同构，$p$ 的整个像恰为全列空间。
* [OrderRead.build](./OrderReadProof/OrderReadMain.lean) 给定一张单射 $i:D\oplus C\oplus C\to W$，交型在其上写成 $g(u,b)-g(v,a)$，在 $D$ 上为零。实际给出两列 $i(x,u,v)$ 与 $i(y,v,-u)$，验证两列分离、四阶旋转、首列像与指定单列像的精确相等、两两交型相同。不要求写成对角后再验。没有交型要求时取零型即可。

## 几何对接

第 553 页的下界可将所有实际箭头的右 $K$ 基取为 $a_0$ 项，令 $T=H(-q)^{a_0}$，$s$ 为这批实际箭头的直和，$V$ 取 $H^N(V_{\rm cov})^-$，$p=\sigma^*$。在 $H$ 上选 $\lambda_1$，$\lambda_2=\pm J^*\lambda_1$。对每份读数在实际箭头空间中取有理线性截面，用其在 $\lambda_1$ 的坐标给出提升到 $T$。四阶转动与 $K$ 系数可交换。$s$ 的核为霍奇子结构，受 $J^*$ 的同时作用保持，因这里 $J^*$ 为霍奇圆四分之一转，Tate 扭不改此圆。这正是 [Witness](./OrderReadProof/OrderReadTrace.lean) 的输入。这个接口不要求 $p$ 保霍奇型。$T$ 上一整份转动稳定性不需要从 $V$ 上的额外自同构取得。

## 已完成的核验

固定 Lean 4.37.1 与 mathlib 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf。使用单线程、零信任和警告报错。5 个本地模块由源码重新编译，检查 15 份声明的公理和 13 条证明项依赖路径，逐模块做内核回放，再作 leanchecker --fresh OrderReadAudit。结果均通过，峰值提交量 3813 MiB。所用公理仅 propext、Classical.choice、Quot.sound。原始记录在 [AUDIT.txt](./OrderReadProof/AUDIT.txt)，SHA-256 为 8deb5b565fa63bcb12bb2dba74f045845e55d10ab76ebd3a702bb6fa8f281b37。
