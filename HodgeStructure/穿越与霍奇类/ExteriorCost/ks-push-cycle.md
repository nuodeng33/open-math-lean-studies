# 任意底曲线的次数与覆盖表示的乘积

取极一般二次极化 K3 的 Kuga–Satake 一次结构。设有限 Galois 覆盖 $C\to B$ 的一份 $d$ 维不可约复表示接收到这份一次结构的有理霍奇像。记 $k=\operatorname{gon}(B)$。则
$$
                   \boxed{ d\,k\ge126,\qquad
                         g(B)\ge 2\left\lceil126/d\right\rceil-3. }
$$
这可以不经大覆盖的 Galois 闭包直接取得。

事实上，[非交换特征稿第一节](./ks-nonabelian-base.md)中的两张原重数丛 $E,F$ 秩都是 $d$。选择次数 $k$ 的有限态射 $p:B\to\mathbb P^1$。两张丛 $p_*E,p_*F$ 秩都为 $dk$，其上的全部截面空间都没有改变。利用层乘法
$$
                  (p_*E)\otimes(p_*F)\longrightarrow p_*(E\otimes F)
$$
把原来的十九份泛函拉回。仍是完全相同的 Clifford 块和无交叉项的固定补，故由[二列方体](./ks-spin-cube.md)得 $dk\ge126$。这里直接在带有旋量配对的那一条曲线上取 $p$，不需要同步提升该铅笔在十九个方向上的形变。若给定的曲线是铺开中的特殊点，为保证上述 $k$ 可用，可把连同铅笔在内的原始数据一同铺开，见下段。

用第 102 份或[一维特征稿第三节](./ks-abelian-base.md)在可数多份代数参数族上铺开时，标记一份 $B\to\mathbb P^1$ 次数 $k$ 的图，加入相对 Hilbert 参数。这仍只有可数多种。若原始极一般 K3 出现这样的数据，便有支配 K3 底的参数支，在其光滑一般点仍有同次数铅笔、同一群作用和相应非零霍奇映射。此处只用一次，这可避免把特殊曲线上的最小次数误当成族中一般最小次数。后面的 $g$ 和 Clifford 指数的复合估计也可直接分别用在原始曲线上。相应的 $g(B)-\operatorname{Cliff}(B)$ 下界由存在一份计算该 Clifford 指数的线丛时的度数和截面条件结合可数铺开证明，或在固定属的光滑族上用 Clifford 指数下半连续性。

再用 [Brill–Noether 的次数界与 Coppens–Martens 不等式](https://arxiv.org/pdf/1607.01410#page=3)
$$
         k\le\lfloor(g(B)+3)/2\rfloor,\qquad
         k\le\operatorname{Cliff}(B)+3\quad (g(B)\ge4)
$$
得所述属界。低属时直线和椭圆曲线分别用次数一、二即可。

特别地，对有限阿贝尔群作用的商中的曲线，按[一维特征稿第四节](./ks-abelian-base.md)取稳定子群的商。结合 [Clifford 指数限制](./ks-clifford-index.md) 得
$$
           k\ge126,\qquad
           g(B)\ge255+\operatorname{Cliff}(B)\ge255+123=378.
$$
确切地，此处指相同 Kuga–Satake 簇的幂之子阿贝尔簇的同源对象再除有限阿贝尔群，商中任一不可约曲线的正规化。对群中所有不可约表示维数都至多 $d$ 的一般有限群商，同理改为 $k\ge\lceil126/d\rceil$，不使用最后一维特征的专门不等式。

合用同组 K3 第 109–110 份的整数证书，以上的 $126$ 可替换为 $127$，有限阿贝尔商的属下界由 $378$ 提高到 $379$。证书不在本份整数复算中。
