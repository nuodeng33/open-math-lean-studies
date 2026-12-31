# 为什么四维问题会卡在六维实际余维的系数上

本页给出一个反向传回构造。**没有假定原类已经代数。** 对光滑射影超曲面中的任意本原有理霍奇类，都可在高两维、任意高的某些次数上造出一份真实霍奇类，原类的代数性可以从它拉回。伴随的霍奇轨迹具有可以直接估算的实际余维。

## 1　构造

设 $N=2n+2,\ n\ge1$，$X=V(f)\subset\mathbb P^{N-1}$ 是次数 $e\ge3$ 的光滑超曲面，$0\ne\lambda\in H^{2n}(X,\mathbb Q)_{\rm prim}^{n,n}$。取 $k\ge1,\ d=ek$。在 $\Pi=\mathbb P^N$ 上取 $N$ 份一般的 $k$ 次式 $A_1,\ldots,A_N$，其公共零点 $B$ 是 $k^N$ 个横截点。增加坐标 $u$，在 $\mathbb P^{N+1}$ 内令
$$
                Y=\{f(A_1,\ldots,A_N)+uV=0\},\qquad \deg V=d-1 .
$$
$V$ 为一般多项式，允许使用 $u$。记 $G=Y\cap\Pi$。

$G$ 在 $B$ 外光滑。固定 $x\in\Pi$，指定 $A(x)\ne0$ 时，$f(A(x))=0$ 是光滑条件，且可独立指定各 $A_i$ 的一阶喷射，所以一般参数避开带标记的奇点。在 $B$ 上 $A_i$ 是局部坐标，故 $G$ 的每一奇点就是 $X$ 的锥顶。一般 $V$ 在有限集 $B$ 上均非零，故 $Y$ 在 $G$ 上光滑，在 $u\ne0$ 处由 Bertini 光滑。

吹起 $B$。在 $\widehat\Pi=\operatorname{Bl}_B\Pi$ 上由 $A_i$ 得到无基点映射到 $\mathbb P^{N-1}$，$\widehat G$ 是 $G$ 的光滑严格变换，也就是 $X$ 的逆像。每个例外截面 $X_b$ 都同构到 $X$。在 $\widehat Y=\operatorname{Bl}_B Y$ 中同一个 $\widehat G$ 是光滑 Cartier 除子。记
$$
             X\xleftarrow{p}\widehat G\xrightarrow{j}
                \widehat Y\xrightarrow{\pi}Y,\qquad
             \mu=\pi_*j_*p^*\lambda .
$$
$H$ 表示超平面拉回，$E_b$ 为 $\widehat Y$ 上的例外除子。因为 $V(b)\ne0$，$Y$ 上的 $u$ 在 $b$ 处恰以 $e$ 阶消失，故
$$
              [\widehat G]=H-e\sum_b E_b,\qquad
              p^*h_X=(kH-\sum_b E_b)|_{\widehat G}.
$$

## 2　严格的反向常数

首先
$$
                          \pi^*\mu=j_*p^*\lambda .
$$
每个 $E_b\simeq\mathbb P^{N-1}$ 与 $\widehat G$ 横截于 $X_b$，右侧在 $E_b$ 上的限制是 $X_b$ 上 $\lambda$ 向 $\mathbb P^{N-1}$ 的推前，为零。吹起分解中，来自点的各中次例外项在自己的 $E_b$ 上限制非零，在其他例外除子上为零，故这些项的系数全零。由 $p^*h_X$ 的等式、$h_X\lambda=0$ 及 $\pi_*E_b$ 上正维支撑的消失，还得到 $h_Y\mu=0$。

现用自交与投影公式
$$
       p_*j^*\pi^*\mu
          =p_*\left((H-e\sum E_b)|_{\widehat G}\,p^*\lambda\right)
          = \boxed{\,k^{N-1}(1-d)\lambda\,}.                        \tag{1}
$$
这里 $p_*H=k^{N-1}$，因为一般纤维是 $N-1$ 张 $k$ 次式切出的曲线的严格变换，$p_*(E_b|_{\widehat G})=1$。一般纤维的计算也可在 $\widehat\Pi$ 上先对 $H(kH-\sum E_b)^{N-1}$ 取次数，再用正则嵌入 $X\hookrightarrow\mathbb P^{N-1}$ 对 $\widehat G$ 横截拉回。所有箭头是代数对应。因此 $\mu$ 为非零本原有理 $(n+1,n+1)$ 类，并且
$$
                         \mu\text{ 代数}\iff \lambda\text{ 代数}.
$$
这不要求预先知道 $\widehat G$ 上的全部类已代数。

## 3　真实余维和小系数的缺口

保持 $f$ 固定，$A_i,V$ 在上述一般开集内自由变化。吹起和严格变换组成光滑射影族，故 $\mu$ 沿参数平坦且始终为霍奇类。方程映射的微分，除了全部 $uS_{d-1}$，在 $u=0$ 上还有
$$
                     \sum_{i=1}^N f_i(A)\,\delta A_i ,
                 \qquad f_i=\partial_i f .
$$
在 $\mathbb C[\Pi]$ 中 $f_i(A)$ 生成高度 $N$ 的理想，因为它们的射影公共零点恰为 $B$。故为正则列，其最小一次关系的系数次数至少 $k(e-1)>k$。所以这份微分在全部 $\delta A$ 上单射。由解析秩定理，承载 $\mu$ 的一条真实分支余维至多
$$
              \binom{d+N}{N}-N\binom{k+N}{N}
              =\left(1-\frac{N}{e^N}\right)\frac{d^N}{N!}
                          +O_{N,e}(d^{N-1}).                        \tag{2}
$$
这来自实有的方程族，不使用形式切空间代替分支。

特别地，对任意次数的四维超曲面，$N=6$，对应的六维超曲面上实际余维的幂是六。多阶支撑的 $c d^{n'+3}$ 在 $n'=3$ 时也正好是六次幂，但 $c$ 很小。如果能把六维结果扩到**每一份固定的 $c<1/6!$**，则对给定 $e$，在 $(1-6/e^6)/6!$ 与 $1/6!$ 之间取 $c$，由 (2) 与 (1) 将得到所有光滑四维超曲面的有理霍奇猜想。这解释了为什么此处只看幂次会高估进展。没有证明所需的系数加强。

更一般地，即使能处理所有存在某个小余维支撑除子的类，也须面对这个例子。$\mu$ 已支撑在一张超平面截面 $G$ 上，且其奇点只有指定光滑锥型，但任意低两维的原问题仍然可以藏在这些类中。
