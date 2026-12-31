# 三维中任一给定有限阿贝尔群就是整个 Griffiths 挠群

本页独立于循环覆盖商的计算。它合用加权中心、整弱 Lefschetz、全系数支撑和余维二 Bloch 映射。两条证明所需的高次假设不同。结论仍为手证。

**结论。** 给定任意有限阿贝尔群 $G$ 和整数 $r\ge0$，有单连通光滑复射影三维簇 $Y$ 满足
$$
 \boxed{\begin{aligned}
     \operatorname{im}\mathrm{AJ}^2_Y&\simeq\mathbb Z^r\oplus G,\\
     \mathrm{CH}^2(Y)_{\rm tors}
      &=\mathrm{CH}^2(Y)_{{\rm hom},{\rm tors}}
                 \ \xrightarrow{\sim}\ \operatorname{Griff}^2(Y)_{\rm tors}
                              \ \simeq G .
 \end{aligned}}                                                     \tag{1}
$$
这里同调为零一律取整 Betti 类，$\operatorname{Griff}^2(Y)=\mathrm{CH}^2(Y)_{\rm hom}/\mathrm{CH}^2(Y)_{\rm alg}$。可以要求 $Y$ 的**全部整 Betti 群无挠**。第一行的像在两个循环群上都有群截面。未断言整个 Griffiths 群或 Abel–Jacobi 核有限生成。

## 1　使用的外部定理

[Alexandrou 与 Schreieder，Forum of Mathematics, Sigma 2023，定理 1.1 及引理 4.5](https://doi.org/10.1017/fms.2023.51) 对光滑射影复簇及每个素数 $\ell$ 给出
$$
  \mathrm{CH}^2(Y)[\ell^\infty]\ \xrightarrow{\sim}\
        N^1 H^3_{\rm et}(Y,\mathbb Q_\ell/\mathbb Z_\ell(2)).
                                                                    \tag{2}
$$
具体地，定理 1.1 在一般域上要求 $\ell$ 可逆，并需商去 $M^3(Y)$。引理 4.5 在代数闭域的光滑射影情形使这个商项为零，且原映射就是 Bloch 映射。在复数域的整同调零挠子群上，按该引理及引言引用的 Bloch 命题 3.7，它与 Griffiths 的 Abel–Jacobi 一致。因此经典整 Abel–Jacobi 在同调零的**余维二** Chow 挠子群上单射。该单射在代数闭域的基础是 Bloch 和 Merkurjev–Suslin 的结果，参见该文定理 1.1 前的说明及其所引 MS 第 18 节。这里只在余维二使用。

(2) 的 $N^1$ 是某个真闭代数集补集上消失的类。以有限 $\ell$ 幂系数作复比较，再取直极限，可直接使用 Betti 的 $\mathbb Q_\ell/\mathbb Z_\ell(2)$。固定一个 Tate 周期后，全部素数分量的直和对应 $\mathbb Q/\mathbb Z$。每个元素只用有限多个素数，支撑可取有限并。

## 2　包含全部非零自由秩的证明

在第 30–31 页取 $n=2$ 和所给的 $r,G$。该处 $Y$ 的完整 AJ 像为 $\mathbb Z^r\oplus G$，并已有一份到 $\mathrm{CH}^2(Y)_{\rm hom}$ 的群截面。因 (2) 的单射，$\mathrm{CH}^2(Y)_{{\rm hom},{\rm tors}}$ 恰好经 AJ 同构到这份像的挠部 $G$。这里的上界只用 AJ 像的挠部，$r$ 不必为零。又 $H^4(Y,\mathbb Z)$ 无挠，故全部 Chow 挠元均同调为零。

令 $A=\mathrm{CH}^2(Y)_{\rm alg}$。代数等价于零的子群可除，因它由光滑射影曲线上零次除子类群经对应的像生成。它的 AJ 像必为有限生成阿贝尔群中的可除子群，因此为零。由 (2) 知 $A$ 无挠。若 $\bar z$ 为整 Griffiths 群的 $k$ 挠元，取原像 $z\in\mathrm{CH}^2(Y)_{\rm hom}$，则 $kz\in A$，可写 $kz=ka$，$a\in A$。所以 $z-a$ 为一份真实 Chow 挠元。其唯一性来自 $A$ 无挠。由此得 (1)。这几步也说明不能直接将任意商群中挠元假装成原群的挠元。

## 3　整个挠部的一条独立短证

若只取 (1) 第二行，可以不调用 Nori 的高次连通性、整角环面的混合霍奇零值及未知循环的有理提升。令 $V^5$ 是第 30 页的普通五维簇。任取一张光滑很丰沛截面 $X^4\subset V$，再取 $Y^3\in|dL|$ 很一般，$L$ 是 $X$ 上的很丰沛线丛，$d\ge5$。整弱 Lefschetz 给
$$
      H^3(X,\mathbb Z)=0,\qquad H^4(X,\mathbb Z)_{\rm tors}=G,\qquad
                  H^3(Y,\mathbb Q/\mathbb Z)\supset H^3(X,\mathbb Q/\mathbb Z).
$$
中间一式用 $H^4(V)\to H^4(X)$ 的无挠余核。由 Bockstein，
$$
       H^3(X,\mathbb Q/\mathbb Z)\simeq H^4(X,\mathbb Z)_{\rm tors}=G .
$$
[全系数支撑包含，见 W1193](../1193-任意系数的中次限制与确切整除指数.md)只要末次一枚局部角环面避开支撑及整杯盘张成，不用权零值引理。它给
$$
         N^1 H^3(Y,\mathbb Q/\mathbb Z)
                     \subset i^*H^3(X,\mathbb Q/\mathbb Z).
$$
$L^d$ 在 $d\ge5$ 时有第 28 页所需的坐标乘积方向、喷射分离及一般 Lefschetz 铅笔。故 (2) 给出全部 $\mathrm{CH}^2(Y)_{\rm tors}$ 的阶至多为 $|G|$。

反向第 30 页的挠生成元在 Chow 中已有各自的整阶关系。它们限制至 $X$ 后仍有完整 Betti 阶，限制到 $Y$ 后因 $H^4(Y,\mathbb Z)$ 无挠而同调为零。第 31 页第 4 节的独立整格论证给它们在 $J^2(Y)$ 中仍保持原来的全部阶和独立关系。换言之，若 $\lambda\in H^4(X,\mathbb Z)_{\rm tors}$，取 $\widetilde\lambda\in H^4(X,Y;\mathbb Z)$ 在它上方。因相对整群无挠，$\widetilde\lambda_{\mathbb C}$ 在 $H^3(Y,\mathbb C)$ 模整格的阶恰为 $\lambda$ 的阶，进一步模 $F^2$ 因 $F^2\cap H^3(Y,\mathbb R)=0$ 仍保阶。带支撑的实际整循环使这一值就是对应截面循环的 AJ 值，差统一符号。故上下界相合。

甚至下界也可以完全不用比较 AJ 值。第 30 页的挠生成元在 $X$ 的整上同调中生成 $G$，而它们在 Chow 中已有同阶关系，故 $|\mathrm{CH}^2(X)_{\rm tors}|\ge |G|$。将 (2) 先用于 $X$，即得 $N^1H^3(X,\mathbb Q/\mathbb Z)=H^3(X,\mathbb Q/\mathbb Z)$。有限多个支撑可由很一般 $Y$ 适当相交，因而这些类限制后仍有真支撑，且由整弱 Lefschetz 和泛系数定理保持单射。再用 (2) 于 $Y$ 也给同一下界。

此短证未计算非挠方向，但已知整 Chow 挠群有限。代数等价子群仍然可除，它不可能含非零挠元，因为其中若有非零 $\ell$ 挠元，反复除以 $\ell$ 会得到无界的 $\ell$ 幂阶，违背全部 Chow 挠群有限。因此第 2 节的商群提升证明照旧适用，无须对这个较低截面先断言完整 AJ 像可数。

两种构造中 $H^1(Y,\mathbb Z)=0$，$H^2(Y,\mathbb Z)$ 自由，$H_2(Y,\mathbb Z)\simeq H_2(X,\mathbb Z)$ 由 $H^3(X,\mathbb Z)=0$ 知无挠。泛系数定理和整对偶随后给出全部整上同调无挠。两张通常截面的次数还可取很大以使 $K_Y$ 很丰沛。

## 4　文献比较与边界

- [Schoen 的例子](https://doi.org/10.1007/BF01444739)和 [Schreieder 的导言及定理 1.1](https://www.iag.uni-hannover.de/fileadmin/iag/homepages/schreieder/publications/Griffiths.pdf#page=1)讨论 Griffiths 挠现象。后者的无限二挠主例在余维三。本页只取余维二，目标是整个挠子群和完整经典 AJ 像的指定。
- [Colliot-Thélène 与 Voisin，定理 2.7 及命题 4.1](https://arxiv.org/pdf/1005.2778#page=6)给出整不分歧商描述和每个素数分量的有限余型限制。这不自行给出给定的有限群恰好全部出现。
- [Patel 与 Ravindra，Advances in Mathematics 2017](https://doi.org/10.1016/j.aim.2017.05.018)研究余维二 Chow 挠的 Lefschetz 性质。应同时阅读[作者勘误](https://www.math.purdue.edu/~patel471/torsion_erratum.pdf)。它保留到 $J^2/J^2_{\rm alg}$ 的挠单射，另一个以 $J^2_0$ 为分母的加强在勘误中附加了假设。本页不使用这两份环面相等的断言。
- 未查见上述几份文献已包含 (1) 的全部同时指定。此为针对性比较，不作首创声明。
