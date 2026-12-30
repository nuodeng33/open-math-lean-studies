# 二十一个二次槽，剩余问题是一枚明确的整行列式类

沿用[第一份](./01-range.md)。有两种情形，二十一个位置全是 S，或前二十个是 S，末位置是 $S'$。以星号记末位置。用 $\mathcal A$ 记[第二份](./02-matching.md)已经算出的饱和配对格，在混合情形中包含 $\xi$ 的修正。

取 R 的有向整基 $r_1,\ldots,r_{20}$。对向量列表写
$$
    \operatorname{Alt}(v_1,\ldots,v_n)=
      \sum_{\pi\in\mathfrak S_n}\operatorname{sgn}(\pi)\,
                 v_{\pi(1)}\otimes\cdots\otimes v_{\pi(n)} .
$$
不除阶乘。先在全 S 情形定义
$$
               D=\operatorname{Alt}(t,r_1,\ldots,r_{20}).
$$
以 $\iota$ 作用于末槽得 $D'$。因 $\iota(t)=s t'$、$\iota|_R=1$，$D'$ 同样整。这两枚都是霍奇类，由超越格的最高外幂知。它们各自在相应完整张量格内本原。确实约定第一位置取 e，其余二十个位置依次取 R 的指定基坐标，都读出一。

记 $\mathcal M(J)$ 为偶数大小的位置集 J 上，全部完全匹配所给 $\delta$ 乘积的和，每份只取一次，全部取正号。以下的正号写法只需在模二时与交替和一致。记 $I=\{1,\ldots,20\}$。

## 一　整修正

置
$$
 \begin{aligned}
 P={}&h_*\mathcal M(I)
       +\sum_{i<j\in I}
         (\delta_{i*}h_j-\delta_{j*}h_i)\,
                       \mathcal M(I\setminus\{i,j\}),\\
 P'={}&s h'_*\mathcal M(I)
       +\sum_{i<j\in I}
          \xi_{ij,*}\,\mathcal M(I\setminus\{i,j\}) .
 \end{aligned}
$$
两者均在 $\mathcal A$ 内。我们证明
$$
                        C=\tfrac12(D-P),\qquad
                        C'=\tfrac12(D'-P')                         \tag{1}
$$
都是整类。这里的整除完全在 Betti 格中进行，没有对代数循环除以二的步骤。

在完整的二十二个 S 位置上，令
$\mathcal V=\operatorname{Alt}(e,f,r_1,\ldots,r_{20})$。
模二时它等于 $\mathcal M(\{1,\ldots,22\})$。证明在对偶格模二代入任意二十二个向量。右边是非退化交替型的配对和，若两枚输入相同，则它们互配的项为零，其余项交换这两个位置逐对抵消。故该多线性型交替。在辛基上精确一项非零，因此它与同一空间上唯一非零的顶次交替型相等。

用 h 收缩 $\mathcal V$ 的第一槽，得到 $\pm D$，因为 $(h,e)=s^2d,\ (h,f)=1$。同样收缩匹配和，得到把 h 逐个放入二十一个位置、其余全部匹配的和，模二正是 P。所以 $D-P$ 可除以二。

令 $\Phi:\Lambda\to\Lambda'$ 为 $\varphi$ 通过配对给出的整同态，即
$$
                  \Phi(e)=s^2e',\quad
                  \Phi(f)=f',\quad\Phi|_R=s .
$$
它保持霍奇型，且 $\Phi(h)=s^2h'$。在末槽应用它，有
$$
          \Phi_*(D)=s D',\qquad \Phi_*(P)=s P' .
$$
为了由此证明 $C'$ 整，在 s 偶数时还需多检查一份分量。按末槽的 $e,f,R$ 分开。e 和 R 上 $\Phi_*$ 都已带 s 的因子。末槽 f 的系数在 D 中含 $s^2d$，在 P 中同样含 $s^2d$，后一个断言来自
$$
       \operatorname{coeff}_{f_*}
                    (\delta_{i*}h_j-\delta_{j*}h_i)
                 =e_i h_j-e_j h_i
                 =s^2d(e_i f_j-e_j f_i).
$$
故在 $D-P$ 的这份系数中，二与 $s^2$ 均可整除，进而 $2s$ 也可整除。于是整个 $\Phi_*(D-P)$ 都含 $2s$ 因子，得 (1)。

## 二　没有更多整分母

取 R 中一枚平方负二的向量作反射，恒等延拓到 U，并在所有位置同时作用，记作 $\rho$。这是整格运算。它固定全部普通配对与 $\xi$，对 D 或 $D'$ 作用为负一。这里**无需**这份反射由实际代数对应给出。

第一份的有理分解表明，任一整霍奇类 x 均为有理配对项加 $\lambda D$ 或 $\lambda D'$。则 $(1-\rho)x$ 是 $2\lambda$ 乘相应体积张量。

由本原性 $2\lambda$ 是整数。分别减去 $2\lambda C$ 或 $2\lambda C'$，剩余是整的有理配对项，故已属于 $\mathcal A$。又 $C,C'$ 的反射差恰为 D 与 $D'$，因此分别得到直和
$$
       \mathrm{Hdg}_{2,\ldots,2}=\mathcal A\oplus\mathbb Z C,
        \qquad
       \mathrm{Hdg}'_{2,\ldots,2}=\mathcal A\oplus\mathbb Z C'.
$$

特别在 $S^{20}\times S'$，其它各 Künneth 分量都至多有二十个二次位置。由第一、二份，它的整霍奇猜想与 **$C'$ 的整代数性** 等价。有理行列式的代数性即使另行证明，也不能直接代替这个整问题。
