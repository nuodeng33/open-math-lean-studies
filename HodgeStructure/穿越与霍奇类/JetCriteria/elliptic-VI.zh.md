# 椭圆辅助曲线（六）任何真正的霍奇关联都会在两份原簇和两条曲线上产生中次反例

**工作手证，待复核。** 令 $X$ 为任意光滑连通复射影 $n$ 维簇，取 [III](./elliptic-III.zh.md) 的一枚有理椭圆曲线 $E$，亦可取 IV 第二节的任一枚。取 $V=H^1(E,\mathbb Q)$，令
$$
                         G=\operatorname{Hg}(H^\bullet(X)\oplus V)
$$
为联合霍奇群。由 I，$\operatorname{Lie}G$ 内有唯一一份有理单理想 $\mathfrak s$ 同构地投到 $\mathfrak{sl}(V)$。

以下四条件等价。

1. $\mathfrak s$ 在 $H^\bullet(X)$ 上作用为零。
2. 任何 $X^r\times E^m$ 的有理霍奇类均由两端的有理霍奇类外积张满。
3. 在 $X^2\times E^2$ 的中次，任何有理霍奇类都没有沿 $E$ 两份一次张量中 $\operatorname{Sym}^2 V$ 的分量。
4. 对每个 $a$，均有
$$
          \operatorname{Hom}_{\rm HS}\!
                  \left(\operatorname{Sym}^2 V(1),
                           \operatorname{End} H^a(X,\mathbb Q)\right)=0 .
$$

**如果它们不成立**，则有理霍奇猜想在 $X^2\times E^2$ 的余维 $n+1$ 已失败。失败类可在一个指定的 Künneth 分量中给出。这里并未找出满足失败前提的 $X$，故不构成反例。

## 一　只需检查中次的一个对称平方

$1\Rightarrow2$ 已见 IV，联合群含单独作用在 $V$ 上的 $\operatorname{SL}(V)$，故不变量只能用交替配对。由该配对无对称项得 $2\Rightarrow3$。

若 4 不成立，任取一枚非零态射。由 Poincaré 配对有
$$
   \operatorname{End}H^a(X)
     \simeq H^a(X)\otimes H^{2n-a}(X)(n)
                     \subset H^{2n}(X^2)(n).
$$
$V$ 的交替配对在 $\operatorname{Sym}^2V(1)$ 上诱导一份完美有理配对，故可取这枚态射的张量：
$$
    0\ne z\in \operatorname{End}H^a(X)\otimes\operatorname{Sym}^2V(1)
                    \ \subseteq\ H^{2n+2}(X^2\times E^2)(n+1).
$$
它是有理 $(0,0)$ 类，违反 3。这证明 $3\Rightarrow4$。

若 1 不成立，取一份 $\mathfrak s$ 在其上非平凡的 $H^a(X)$。霍奇圆通过伴随作用保持该单理想。将投影 $\mathfrak s\to\mathfrak{sl}(V)$ 的逆和在原簇上的作用复合，有非零有理霍奇映射
$$
          \operatorname{Sym}^2V(1)\ \simeq\ \mathfrak{sl}(V)
                      \longrightarrow \operatorname{End}H^a(X).
$$
它与霍奇圆等变是因为两处投影均与伴随作用相容。第一同构来自交替配对，正是无迹内同态部分。故 $4\Rightarrow1$。

## 二　为何失效会直接反驳代数性

由 IV 的式 (1) 对 $X^2$ 使用，**任何实际代数类**在 $E^2$ 的两个一次槽上都只有交替配对。因此第一节的 $z$ 必非代数。这里恰是好约化假设出现之处。若省去它，单是出现这种霍奇态射绝不能反驳一般霍奇猜想。例如 $X=E$ 时恒等已给上述关联，而且对角的乘积能给它代数实现。

因此，若只知 $X^2\times E^2$ 的中次有理霍奇猜想成立，也已经推出全部混合幂中的分离。若再知道原 $X$ 的所有幂成立，便推出所有混合幂成立。这与一般任意两簇之间的混合幂问题不同，这里只需一个无复乘椭圆因子，且选取时使用了原簇的一处好约化。

## 三　一项足以排除关联的算术条件

若对 $H^\bullet(X)\oplus V$ 的联合表示，某个 $\ell\ne q$ 上的连通代数单值群已知包含于其 Mumford–Tate 群的扩标量，则第 1 条必成立。因为在该群中有正维惯性子群，在原簇上作用恒等，在 $V$ 上却有无限幺幂像。取其李代数和投到 $V$ 的 $\mathfrak{sl}_2$ 的各提升作括号，即得只在 $V$ 上作用的全部 $\mathfrak{sl}_2$。这些括号位于联合 Mumford–Tate 群的导出李代数，因而也在联合霍奇群内。扩标量忠实即得所求。

例如 $X$ 本身为阿贝尔簇时，对 $X\times E$ 可直接用 III 引用的定理 2.12，全部上同调是一次的外幂。更一般地，若 $H^\bullet(X)$ 已由若干阿贝尔簇各幂的上同调与 Tate 扭转经实际代数对应满到，亦可在源上用同一定理。先把这些对应放到同一份有限生成扩张上。霍奇与 $\ell$ 进比较在商上由实际对应保证，取导出李代数时标量扭转无影响。故这两类输入对 IV 所列**全部**显式曲线都不需有限除外表。对任意 $X$，本页没有假设或证明上述联合包含。
