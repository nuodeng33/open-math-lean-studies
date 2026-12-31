# 任意原簇乘很一般曲线的整不分歧商与 Griffiths 挠群

对任一光滑连通复射影 $X$，写
$$
       L^j_X=\operatorname{im}\big(H^j(X,\mathbb Z)
                           \to H^j(\mathbb C(X),\mathbb Z)\big),
       \qquad D^j_X=\left(H^j_{\rm nr}(\mathbb C(X),\mathbb Z)
                                                 /L^j_X\right)_{\rm tors}.
$$
如[第 79 份](./79-curve-coniveau.zh.md)，取相对 $X$ 的很一般亏格 $g\ge1$ 曲线 $C$，也可取所述循环覆盖族。则
$$
             \boxed{D^j_{X\times C}
                   \simeq D^j_X\oplus D^{j-1}_X\otimes H^1(C,\mathbb Z)}
                                                                    \tag{1}
$$
在每个 $j\ge1$ 同时成立。特别地，
$$
        \operatorname{Griff}^2(X)_{\rm tors}
                    \ \xrightarrow{\sim}\
                                  \operatorname{Griff}^2(X\times C)_{\rm tors}.
                                                                    \tag{2}
$$
这里对 $X$ 不要求单连通、奇次消失、已知代数循环或对称性。

## 1　分别核验每个分母

对 $A=\mathbb Z$ 或 $\mathbb Z/m$ 记 $L^j_X(A)$ 为上述相应的全局泛点像。由[第 65 份第 2 节](./65-symbol-degree.zh.md)的整泛点无挠及低一次留数群无挠，
$$
             D^j_X[m]\simeq
             \ker\big(L^j_X/m L^j_X\to L^j_X(\mathbb Z/m)\big).      \tag{3}
$$
确实 $m\eta$ 为一份整全局泛点像时取其模 $m$ 余类。反过来，系数长正合列取有向极限后，右端元素可在整泛点群内精确除以 $m$，且除后每份留数都为零。改变整代表正好改变一份整全局泛点像。$m\mid m'$ 时右端按乘 $m'/m$ 接入，与左端包含相容。

第 79 份对 $r=1$ 给
$$
     L^j_{X\times C}(A)=L^j_X(A)
                  \oplus L^{j-1}_X(A)\otimes H^1(C,\mathbb Z).
$$
顶次曲线项总是点支撑。这个等式与整系数到有限系数的约化相容，故 (3) 逐项分裂。取全体分母即得 (1)。这是整不分歧群模全局像的**挠部**，未把全部不分歧类都假定为全局像的有理倍数。

## 2　为何三次只剩原簇

由[Colliot-Thélène–Voisin 第 4 节](https://arxiv.org/pdf/1005.2778#page=15)，$H^2_{\rm nr}(\mathbb C(X),\mathbb Z)$ 已全部来自 $H^2(X,\mathbb Z)$，故 $D^2_X=0$。亦可由 Bloch–Ogus 谱序列 $(0,2)$ 的出微分目标因支撑次数超过上同调次数而全为零得到。再由同文定理 2.7，$D^3_X=\operatorname{Griff}^2(X)_{\rm tors}$。于是 (2) 成立，所用第一项就是投影拉回。在[第 80 份](./80-curve-integral.zh.md)中，曲线因子可增加整四次霍奇缺口的交叉挠部。这里同一个因子却没有增加整 Griffiths 二次挠部，两个群测量的对象不同。

## 3　提高不分歧次数

若 $\dim X=3$，则 $j>3$ 时整函数域上同调为零。可把每个开集再缩成光滑仿射开部，后者同伦于不高于三维的 CW 复形。故
$$
                   D^4_{X\times C}\simeq
                     \operatorname{Griff}^2(X)_{\rm tors}^{\oplus 2g}.
$$
取[第 76 份](./76-bockstein-threefold.zh.md)的任意有限阿贝尔群 $G$ 输入，连续添加 $q-3$ 张按顺序很一般的椭圆曲线，就在维数 $q\ge3$ 上取得精确的 $D^q\simeq G^{\oplus 2^{q-3}}$。这没有将高次 $D^q$ 直接替换为同阶 Griffiths 群。
