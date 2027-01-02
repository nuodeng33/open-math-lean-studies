# 辛群任意最高权在平衡圆上的平均绝对权。四次矩消去维数损失

对 $\mathrm{Sp}_{2g}$ 取对角圆，标准模的权为 $1,-1$ 各 $g$ 份。给不可约表示，最高权
$\lambda_1\ge\cdots\ge\lambda_g\ge0$（整数），$L=\sum\lambda_i$。按重数为每个权等概率，记随机圆权为 $U$。则当 $L>0$ 时
$$
   \mathbf E U^2 =
   \frac{\sum_i(\lambda_i^2+2(g+1-i)\lambda_i)}{2g+1},
      \qquad \mathbf E U^4<3(\mathbf E U^2)^2.
\tag{1}
$$
特别 $L=2s>0$ 时，按 [358](./sum-pole-field.md) 使用的半权归一，
$$
                        \beta=\tfrac12\mathbf E|U|>\sqrt{s/12}.
\tag{2}
$$

## 一　只用二阶与四阶展开

置 $\rho_i=g+1-i$，$x_i=\lambda_i+\rho_i$。按 [Weyl 特征标公式，Okada 式 (2.5)](https://escholarship.org/content/qt12m158c5/qt12m158c5_noSplash_1358a69bf1896651daa85ce62aabff33.pdf#page=6)，在分离参数 $t_j$ 上取
$$
                   \frac{\det(\sinh(x_i t_j))}
                        {\det(\sinh(\rho_i t_j))}.
$$

将分子除以它的最低总次部分
$$
          \prod_i\frac{x_i t_i}{(2i-1)!}
                   \prod_{i<j}(x_j^2-x_i^2)(t_j^2-t_i^2)
$$
后再令 $t_j=t$，记所得级数 $F_x(t)$。除式在形式上合法，因为除掉奇变量各一次后，关于每批平方变量交替。则
$$
                        \mathbf E e^{tU}=F_x(t)/F_\rho(t).
$$
最低项之比恒等于维数，已在归一化中消去。

置 $T=\sum x_i^2,\ V=\sum x_i^4,\ a=2g+1$。有
$$
 F_x(t)=
  1+\frac{T}{2a}t^2+
   \left(\frac{T^2+V}{16a(a+2)}
                     +\frac{T^2-V}{16a(a-2)}\right)t^4+O(t^6).
\tag{3}
$$
确实对 $\sinh$ 逐列展开，非零项按递增的奇幂 $1,3,\ldots,2g-1$ 加互不冲突的偶增量取。除首项外，仅需最大奇幂增二，或增四，或最后两枚各增二。两枚行列式与原行列式之比，依次为关于各批平方变量的
$$
                         e_1,\quad h_2,\quad e_2.
$$

这里 $e_i$ 为初等对称函数，$h_2=e_1^2-e_2$。由 Vandermonde 行列式的末列换幂直接得出，具体用平方变量为根的首一方程把列 $z^g,z^{g+1}$ 按低次展开即可。各 $t_j=t$ 时三个值为 $g t^2,\binom{g+1}2 t^4,\binom g2 t^4$。乘相应阶乘分母比即得 (3)，$g=1$ 时最后项可写成零。

## 二　负的四阶余项

从 (3) 得
$$
         [t^4]\log F_x(t)=\frac{2T^2-aV}{4a^2(a^2-4)} .
$$
对任一量 $f$ 记 $\Delta f=f(x)-f(\rho)$，则
$$
 \mathbf E U^2=\Delta T/a,\qquad
 \mathbf E U^4-3(\mathbf E U^2)^2
          =\frac{6(2\Delta(T^2)-a\Delta V)}{a^2(a^2-4)} .
$$
写 $\delta_i=x_i^2-\rho_i^2=\lambda_i(\lambda_i+2\rho_i)$，非负且与 $\rho_i^2$ 同序。于是
$$
 \Delta V=\sum_i(2\rho_i^2\delta_i+\delta_i^2)
        \ge\frac{2T(\rho)\Delta T+(\Delta T)^2}g
        =\Delta(T^2)/g .
$$
由 $a>2g$ 得 (1)。

同序不等式另给 $\Delta T\ge (g+1)L+L^2/g$。最后由 Hölder
$$
            (\mathbf E U^2)^3\le (\mathbf E|U|)^2 \mathbf E U^4,
$$
得到
$$
                \beta^2>\frac{2s(g+1)+4s^2/g}{12(2g+1)}
                   \ \ge\ \max\left(\frac{s}{12},
                                      \frac{s^2}{3g(2g+1)}\right).
\tag{4}
$$
这既给 (2)，又让固定 $g$ 后单次放大的半径幂可以对所有幂次取同一个值。
