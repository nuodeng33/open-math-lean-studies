# 12　固定平方十极化和指定的整观察向量，实际等号解析稠密

取 [11](./11-uniform.md) 的格
$$
 L=\Lambda\perp\mathbb Z\delta,\quad
 \Lambda=U_0\perp U_2\perp U_3\perp E_8(-1)^{\oplus2},
 \quad \lambda=e_2+5f_2,\qquad b=e_3+f_3 .
$$
这就是主卷第 857 份的格标记，只重排了双曲平面。记 $\Omega_\lambda$ 为 $\lambda^\perp_\mathbb R$ 内的有向正二平面域，取其极化周期开集。可固定任一连通分支。

**结论。** 任取该域中一点及任意小的复解析邻域，都有一份带标记的射影四维簇，Picard 数恰为二，$\lambda$ 丰沛，且对于同一枚整标记 $b$ 和**全部** $m\ge1$，
$$
               i_{\rm alg}([b/m])=i_H([b/m])=m^2\gcd(m,10).
\tag{1}
$$
每个等号均有恰秩代数扭曲向量丛。还可预先指定两枚不同的奇素数 $p,q\ne5$，使 $-5$ 在两处都是非零平方，并要求证据中只出现 $d=5p^a q^j$ 的 [11](./11-uniform.md) 型模空间，其中 $a,j$ 可同时任意大。

这种结论只给稠密集，不把秩二点的对象延拓到很一般的秩一点。尤其是，即使在这里对所有 $m$ 同时成立，也没有证明主卷第 857 份的很一般点已对所有 $m$ 成立。

## 1　带局部限制的迷向逼近

设 $P\in\Omega_\lambda$。在
$$
                 P^\perp\cap\lambda^\perp\cap b^\perp\cap\delta^\perp
$$
中取 $n$ 满足 $(n,n)=-1/10$。因 $P+\mathbb R\lambda$ 已正三维，其正交补负定，另两条约束不会把剩余空间消尽。于是
$$
                 x_\infty=\lambda/10+n
$$
在 $\Lambda_\mathbb R\cap b^\perp$ 内迷向，与 $\lambda$ 配对一，且正交 $P$。

下面用本原整向量 $\xi$ 逼近这条实直线。只须在 $(x,f_0)\ne0$ 的仿射图上逼近，该图在实射影二次曲面上稠密。其坐标为
$$
 x=e_0+t_\mathbb R-Q(t_\mathbb R)f_0,\qquad
 t_\mathbb R\in K_\mathbb R,\qquad
 K=U_0^\perp\cap b^\perp\cap\Lambda .
$$
可取 $(x,\lambda)>0$ 或 $<0$，只须不为零，因为这里要逼近的是一条线。设 $s=\operatorname{sign}(\lambda,t_\mathbb R)$，选
$$
 D=q^j,\quad C=5p^a,\qquad C/D\ \longrightarrow\ |(\lambda,t_\mathbb R)|.
$$
这是可行的。$\log p/\log q$ 无理，故 $a\log p$ 模 $\log q$ 在圆上稠密且每个尾段仍稠密。选择趋向目标余数的 $a$，再取相应的 $j$，便有 $a,j\to\infty$。

在 $K$ 中取整向量 $t$ 满足
$$
 (\lambda,t)=sC,\qquad
 t\equiv s C f_2+(e_3-f_3)\pmod{qK},\qquad
 t/D\longrightarrow t_\mathbb R .
$$
因 $K$ 沿 $f_2$ 与 $\lambda^\perp\cap K$ 整直和，后者中只需按模 $q$ 的一个陪集逐坐标取近整即可。于是 $Q(t)\equiv-1\bmod q$。令
$$
              \xi=s\left(D^2 e_0+D t-Q(t)f_0\right).
$$
可得
$$
 Q(\xi)=0,\quad (\xi,b)=0,\quad
 (\xi,\lambda)=DC=d,\quad \xi\text{ 本原}.
$$
本原性由 $D^2$ 与 $Q(t)$ 互素。按上式得到的实射影直线极限是所取仿射图中的点。若原点不在图中，取逐次更近的图中点后对角抽取即可。用 $\lambda$ 配对作归一，得 $\xi/d\to x_\infty$。

## 2　三枚向量的整归位

比较 $\Lambda$ 内的两组有序向量
$$
 (\lambda,b,\xi),\qquad (y=d f_0+w,\ z=e_3+f_3,\ x=e_0),
 \qquad w=e_2+5f_2 .
$$
交阵均为
$$
              \begin{pmatrix}10&0&d\\0&2&0\\d&0&0\end{pmatrix}.
$$
两组均生成本原子格。第二组看 $e_2,e_3,e_0$ 三个坐标即可。第一组中 $\lambda,b$ 在每个素数处都独立。若对奇素数 $\ell$ 有 $\xi\equiv A\lambda+B b\bmod\ell$，与 $b$ 配对给 $B=0$，再取半平方给 $5A^2=0$。
在 $\ell\ne5$ 时这与 $\xi$ 本原矛盾。在 $\ell=5$ 时 $\xi$ 的 $e_0$ 系数是 $sD^2$，不为零。模二则 $(\xi,\lambda)=d$ 奇，亦不可能线性相关。

由 [Nikulin 本原嵌入唯一性，参见 Hassett–Tschinkel 命题 2.4](https://www.math.brown.edu/bhassett/papers/Autoequivalences/Autoequivalences.pdf#page=4)，第二组到第一组的指定整等距可延到 $\Lambda$。源格签名 $(2,1)$，幺模目标签名 $(3,19)$，补格秩十九远大于判别群生成元数至多三再加二。这里用的是**整组标记**的匹配。也可按该文前一页的同格类唯一性及补格正交群到判别群正交群的满射，先按指定三枚向量选源等距，再令补格等距匹配幺模拼接。将 $\delta$ 固定就得到 $L$ 的等距。

## 3　恢复曲面与周期

令 $n_\xi=\xi/d-\lambda/10$。它属于 $\lambda^\perp$，平方为 $-1/10$，并趋近于 $n$。在 $\lambda^\perp$ 中把 $P$ 正交投到 $n_\xi^\perp$，得到趋近于 $P$ 的有向正二平面，且正交 $\lambda,\xi$。在这个超平面周期域内再作任意小的很一般扰动。

为什么这个扰动确实能来自 11 的模空间？经第二节的整等距拉回后，该域在 $x,y$ 的共同正交补中。按 [07](./07-pencils.md) 的 Mukai 标记，此补空间的有理等距参数为
$$
          h^\perp_\mathbb Q\longrightarrow\langle x,y\rangle^\perp_\mathbb Q,
   \qquad l\longmapsto (0,l,(l,w)/d).
$$
它把双平面曲面的周期送到扭曲周期，诱导周期域同构。若用相反解扭约定，可将 $w$ 和所用向量同步改号。由 K3 周期定理，在这份域内避开可数个额外代数方向及额外有理自同态的真解析闭集，均能取到 [11](./11-uniform.md) 所用的很一般 $S$。这里可以先取任意标记的 K3，平方二的本原唯一代数方向按正负择取丰沛方向。所得 $X_d$ 的 Picard 格恰为第二节给出的两维除子格。由 11 第一节，$\pm y$ 中与支撑超平面同正锥的一枚丰沛。

把标记送回 $L$。若所取丰沛方向对应 $-\lambda$，整体反转标记即可，该操作不改射影周期，只会将对应 $b$ 的类同时改号。取对偶保持所有秩结论。与 $\lambda$ 的丰沛取向和所选有向周期分支相容即固定正三平面取向；$K3^{[2]}$ 的二阶单值群为 $O^+(L)$，故此处可在所给极化标记分支表述。由 11 得 (1)，并由构造得到要求的复解析稠密性。

本证中的 $\Lambda$ 是排除 $\delta$ 后的幺模 K3 格。把逼近向量预先放入 $\delta^\perp$，避免了在非幺模格内默用本原嵌入唯一性的风险。
