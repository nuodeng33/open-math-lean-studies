# 任何允许方向都可由尖点参数上的真实向量丛检验

工作手证。沿 [172](./172-stationary-reader.md) 与 [173](./173-stable-poles.md)，令 $X$ 光滑连通复射影，$p\ge1,\ \dim X\ge 2$。置 $C=\mathbf P^1$，$D=(s^2=0)$ 在 $s=0$。把 $D$ 粘到一点，得尖点有理曲线 $C_*$，即正规化附近的环为 $\mathbb C[s^2,s^3]$。取任意消去代数类的互补 $(\dim X-p,\dim X-p)$ 复泛函 $\lambda$，并用 [170](./170-pole-sheaf.md) 的
$$
 \mathcal R=\operatorname{fib}\big(R\Gamma(C,\Omega_C^1)
                                        \to R\Gamma(D,\Omega_D^1)\big),\qquad
 \partial:\mathbb C\,ds\hookrightarrow H^1(\mathcal R).
$$
有 $H^1(C_*,\Omega_{C_*}^1)\to H^1(\mathcal R)$，因正规化在 $D$ 上经一点分解。以下取任一实际丛在参数方向的一份微分与一次上同调，用此箭头作读数。

**结论。** 对每个 $e\in V_X$，有一份实际丛 $F$ 在 $X\times C_*$ 上，对所有上述 $\lambda$ 同时有
$$
  (\lambda\otimes 1)
        \operatorname{ch}_{p+1}^{(p,1)}(F)
                      \longmapsto \pm\partial\big(\lambda(e)\,ds\big).
                                                                    \tag{1}
$$
整体号由闭路方向固定。因而这里一阶静止的参数族在**整张射影直线**上都可取为向量丛，而且其在一阶上的指定识别确实来自尖点参数本身。

## 一　先在直线上取一致的丛核

由 173 取得 $I,K,f,V,Q,h$ 及标准一阶识别
$$
       \tau(k+s k')=\bar k+s(\bar k'+h k),\qquad
       \mathcal E=[I\boxtimes\mathcal O_C(-1)\xrightarrow{f-sV}
                                                      K\boxtimes\mathcal O_C].
$$
在 $\mathcal O_X(d)$ 充分高扭后，选取 $K(d)$ 的一组生成截面 $w_i$。由 $H^1(X,I(d))=0$，选取 $w'_i$ 使 $\overline{w'_i}=-h w_i$。在 $K(d)\boxtimes\mathcal O_C(2)$ 中取齐次化的 $w_i+s w'_i$，再加入 $s^2 w_i$ 这一组。从而得到全体满射
$$
              W=\big(\mathcal O_X(-d)\boxtimes\mathcal O_C(-2)\big)^{\oplus l}
                                \longrightarrow K\boxtimes\mathcal O_C.
$$
在零点由第一组生成，在其余点由后一组生成。与 $\mathcal E$ 复合后，沿 $D$ 按 $\tau$ 变为常值满射 $W_0\to Q$。

令 $F_C$ 为 $I\boxtimes\mathcal O_C(-1)\oplus W\to K\boxtimes\mathcal O_C$ 的核，第一项用 $f-sV$。于是 $F_C$ 为整张乘积上的丛，且有正合三角
$$
                       F_C\longrightarrow W\longrightarrow\mathcal E .
$$
限制到 $D$ 后投影到 $W$，将 $F_C$ 识别为常值丛 $\ker(W_0\to Q)_D$，即原点的 $F_0$ 的常值拉回。确实在 $D$ 上第一箭头 $f-sV$ 是层单射，故 (1) 定义所需的同构与 $W$ 的常值标架以及 $\tau$ 同时相容。

## 二　实际粘合

在 $X\times C_*$ 上取 $F_C$ 经正规化推前后与 $F_0$ 在闭点支撑上的推前之间，沿 $X\times D$ 按指定识别取纤维积。得到一份实际向量丛 $F$。可直接局部验证。在尖点附近 $C_*$ 的函数环是
$$
               \mathbb C[s]\times_{\mathbb C[s]/s^2}\mathbb C .
$$
沿 $X$ 取仿射片及适当局部化后仍有此纤维积公式。选 $F_C,F_0$ 的两组局部基，按给定同构在 $s^2=0$ 调成一致。因为矩阵模 $s^2$ 可提且行列式在所求点可逆，缩小邻域就能做到。正规化有限，可把上方需要删的闭集推下再删。因此局部的纤维积是同秩自由模，且其各自拉回带原指定识别。这里不必对任一非平坦相干层作粘合。

将第一节的三角连同 $D$ 上及原点的指定三角代入同伦纤维。三者按 $K$ 理论加性相加，因 $W$ 的读数由固定的 $\mathcal O_X(-d)$ 只给普通代数类，故 $F_C$ 的相对读数是 $\mathcal E$ 的相反数。后者由 172 的两列比较给出。最后实际丛 $F$ 的普通陈特征到相对读数的映射就是同一项，按恒等的参数限制图自然性即得式 (1)。这一论证没有把所有相对 $K$ 类都视为沿尖点的真实丛。

特别地，取贝蒂有理 $e$，若能证明上述实际丛总可在保留指定识别时从一个半正规射影参数上拉回，[142](./142-betti-first.md) 即会消去 (1) 的全部有理霍奇检验。以下把这份参数要求转到普通 Hilbert 概形上。
