# 313　任意偶维的奇权流形族，在雅可比的一份指定纤维中取得体积支撑

工作手证。给光滑连通复射影偶维簇 $Y^n$ 到光滑连通射影曲线 $f:Y\to B$ 的满态射，$g(B)=g\ge1$。在光滑纤维开部取
$$
                  V\subset R^{n-1}f_*\mathbb Q
$$
的一份有理可极化子变分。用 [312](./312-abel-point.md) 的 $A=j_{!*}V[1]$，假定符合该页秩一扭曲集中及 $r-e\ge2$ 的条件。记
$$
  h=\operatorname{rank}V,\quad m_a=\operatorname{rank}(T_a-1),\qquad
  r=(2g-2)h+\sum_a m_a,\qquad
  \kappa=K_B^{\otimes h}\left(\sum_a m_a a\right).
$$
假定 $r\ge 2g-1$，这也由 $r-e\ge 2$ 得到。

按分解定理，$A$ 为 $Rf_*\mathbb Q_Y[n]$ 的直和项。选择一份这样的收放，并使在上同调上保持有理霍奇结构。写
$$
        M=\mathbb H^0(B,A)\ \hookrightarrow\ H^n(Y).
$$
可直接在极化纯 Hodge 模中使用[射影直像及严格支撑分解](https://arxiv.org/pdf/1405.3096#page=22)，或在曲线情形按下页用有理对应构造所需的分裂。设 $0\ne\Delta_M\in\bigwedge^r M$，以交替外积看成 $Y^r$ 上的 $(nr/2,nr/2)$ 有理类。则
$$
    Z_\kappa=\left\{(y_i):\mathcal O_B\left(\sum f(y_i)\right)
                                                \simeq\kappa\right\}
$$
满足
$$
    \operatorname{codim} Z_\kappa=g,\qquad
    \Delta_M|_{Y^r-Z_\kappa}=0,\qquad \Delta_M|_{Z_\kappa}\ne0.       \tag{1}
$$
另外，$\Delta_M$ 在其它**每个** Abel 纤维上的限制为零。

## 一　为何确为同一份类

写 $a=\alpha_r\circ f^r$。由外积直像相容性，在 $Ra_*\mathbb Q_{Y^r}[nr]$ 中有一份直和项
$$
                      (R\alpha_{r*}A^{\boxtimes r})^{\rm sgn}.
$$
逐槽以同一枚箭头作收放，故可按置换取项。每个 $Y$ 的总移位为偶数，不改变实际交换符号。取全局零次后恰是 $\bigwedge^r M$。依 312，该直和项恰为 $\mathbb Q_{\{\kappa\}}$。限制到去点开部，它全零。取点茎时，由适当换底得到对应纤维的上同调，而该直和项从全局到茎是同构。因此得 (1) 的两条限制及其它纤维上的消失。这里不必先有这枚有理类的代数代表。

$B^r$ 到对称幂有限满，次数 $r\ge2g-1$ 的每份完整线性系恰有维数 $r-g$。所以 $\alpha_r^{-1}(\kappa)$ 余维 $g$。从光滑连通簇到光滑曲线的满态射等维平坦，拉回保持余维。于是 (1) 的第一条也成立。

## 二　改变群值坐标的完整判定

取 $B$ 的基点，把 $\alpha_r$ 按此移到 $J(B)$，$\kappa$ 也按此移动，记为 $\kappa_0$。给定任何到另一阿贝尔簇的群同态 $\varphi:J(B)\to A_0$，以及平移 $u$，在 $Y^r$ 上用 $a'=u+\varphi a$。则该类支撑在 $(a')^{-1}(u+\varphi\kappa_0)$，限制到该纤维非零，在所有其它纤维上为零。这由 (1) 直接拉回和比较，也可用上述点层的适当推前。

因此全部这类坐标同时使用时，最高可取到的余维恰为 $g$。这仅指相同形如 $\sum_i u(f(y_i))$ 的阿贝尔簇坐标，因为 $B$ 到阿贝尔簇的任意代数映射经 Abel 映射差平移分解。即使把有限枚这样的读数一起放在目标直积，其像维数仍至多 $g$，指定纤维都包含 $Z_\kappa$。此处不声称其它类型的支撑有相同上限。

单份一般偶维簇的全部中次未必等于 $M$。若使用额外直和项，(1) 仅断言所选 $M$ 的体积。反过来，本页并未以曲线上反常项落在一点断言高维积上的 $nr/2$ 余维代数循环已经存在。
