# 任意高二进范数下，整特殊正交生成的统一上界

沿 [131](./sum-norm-jet.md)，$e=v_2(\mu)>0$，$k\ge r$，$q=\lfloor k/r\rfloor$。新的上界是
$$
 \boxed{\
           v_2(L)\le1+\max_{1\le j\le q}
                 \left(ej+\left\lfloor\frac{k-rj}2\right\rfloor\right).
          \ }                                                       \tag{1}
$$
这里 $L$ 是把整特殊正交不变量写回标记、配对和至多一次体积的最小统一倍率，不是任意代数循环的必要分母。与 131 相比，式中不再损失 $j-1$ 个位置。同时要计两个标签的占用，单独按一个标签的重数选择反射还不够。

## 一　一条实际基方向

完全沿 131 的二进局部约去及反号记号。若反号最小指数 $a$ 非零，取其模二非零的坐标体积式 $\Phi$，最低总对角次数 $\delta$，和一枚实际基下的词，使该词在 $u_1^\delta$ 上的系数模二为非零多项式。记各 $y_i$ 出现的次数为 $c_i$。有
$$
                   c_1\ge2\delta+1,\qquad c_i\ge1,\qquad
                          \sum_i c_i\le k .
$$
按照 131 选取实际补基，使得此系数取值为单位，且所有对偶向量 $t_i\in T$ 满足 $q_T(t_i)=B_L(t_i,t_i)/2$ 赋值恰为 $e$。两批要求都是模二补基空间中的非空开条件，可在有限非分歧扩域内同时达到。

将这枚词中每一枚 $y_1$ 同时换为 $y_1+\lambda t_1$。因为 $t_1$ 是其在 $T$ 内的对偶，其余配对不变，只有
$$
              u_1\longmapsto u_1+2\lambda+2q_T(t_1)\lambda^2
$$
以及基体积乘上 $1+2q_T(t_1)\lambda$。于是 $2^a\eta$ 的读数中 $\lambda^\delta$ 的系数赋值**恰为** $\delta$。确实 $u_i$ 初值均偶，二次项被四整除，基体积的一次项也被四整除。每升一次 $\lambda$ 至少支付一次二。由 $\Phi$ 最低模二对角总次数的定义，少于 $\delta$ 次的对角项另有一次二；多于 $\delta$ 次的则因常数项也为偶数而多支付。恰好 $\delta$ 次时，只有每次都选 $2\lambda$ 才能保留，使用二次项或基体积一次项时又有余量。故对原反号部分 $\eta$，该系数赋值为 $\delta-a$。

## 二　选任意另一行作反射

若 $r\ge2$，取 $i\ne1$，用沿 $t_i$ 的反射 $\rho_i$ 计算 $\eta=(\xi-\rho_i\xi)/2$。读 $\lambda^\delta$ 时，每项将 $c_1$ 个位置中的 $\delta$ 枚改成 $t_1$。在反射项中，
$$
 \begin{aligned}
  \rho_i y_i&=y_i-t_i/q_T(t_i),\\
  \rho_i t_1&=t_1-\big(B_L(t_1,t_i)/q_T(t_i)\big)t_i.
 \end{aligned}
$$

第二行系数均整。若第一行共使用 $l$ 次替换，则分母至多 $2^{el}$，但 $c_1+c_i$ 个相关位置中出现了 $l+\delta$ 枚 $t$。所有其它位置与 $t_1,t_i$ 均正交，故 [132](./sum-shift-valuation.md) 给出每项赋值下界
$$
       -el + e\max\left(0,l+\delta-\left\lfloor(c_1+c_i)/2\right\rfloor\right).
$$
用 $l\le c_i$，未反射部分本身整，得到
$$
       a\le1+\delta+
          e\min\left(c_i,\ \left\lfloor(c_1+c_i)/2\right\rfloor-\delta\right).
$$
令 $j$ 为对所有 $i\ne1$ 取右端 $\min$ 的最小值。由 $c_1\ge2\delta+1,\ c_i\ge1$ 知 $j\ge1$。而对每一枚 $i\ne1$，
$$
                  c_i\ge j,\qquad c_1+c_i\ge2j+2\delta .
$$
第二式只用任一枚 $i$，其余 $r-2$ 枚各用第一式，故
$$
                            rj+2\delta\le k .
$$
所以 $j\le q$，所需 (1) 已在反号部分成立。

当 $r=1$，直接用 $\rho_1$。取系数之后已经替换的 $\delta$ 枚 $t_1$ 都只变号；其余 $c_1-\delta$ 枚 $y_1$ 每次最多付 $2^e$，故
$$
                   a\le1+\delta+e(c_1-\delta)\le1+ek ,
$$
仍为 (1)。由 [131 第二节](./sum-norm-jet.md) 正号部分不可能既比反号更贵又超过 $\lfloor(k-r)/2\rfloor$，证毕。

因此当 $2e\le r$ 时，最大值取于 $j=1$，与 [130](./sum-norm-floor.md) 一致。当 $2e\ge r$ 时，最大值取于 $j=q$，形式上是先付尽 $q$ 枚独立取向的费用，再对尚余位置每两枚付一次二。下一份给出这笔总数的实际下界。
