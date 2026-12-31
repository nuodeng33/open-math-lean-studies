# 同一张 K3 三次积开补，九列任意输入的整留数全部判清

**手证。** 取[第 16 份](./16-all-orders.md)第二节的 $S^3,U,d,p,h$，仍令 $g=2d$。下列结论同时控制一份固定 $U$ 上任意阶的输入。关键在于实际常数表和允许加读数核的常数表给出同一个可解集合。本页最后另说明不受这些结论控制的输入。

## 一　精确像和最低根阶

按三次循环顺序列 $i,j,k$，例如 $i=2$ 时 $j=3,k=1$。曲面输入群为
$$
   H^2(S,\mathbb Z)\otimes\mathbb Q/\mathbb Z
            \simeq \mathrm{CH}^2(S,1)_{\rm tors},\qquad
                     a/N\longmapsto t_N(a).
$$
由曲面的有限比较、整上同调无挠及扭转后严格负权即得，见[第 01 份](./01-bockstein-pfaffian.md)。按一个共同分母 $N$ 写九份任意输入
$$
      \Xi=\sum_{\rm cyc}
       \left(t_N(c_i)_i\,\Delta_{jk}
                 + t_N(a_i)_i\,p_j
                 + t_N(b_i)_i\,p_k\right)\Big|_U .
$$
令 $A=H^2(S,\mathbb Z)$，$L=A/\mathbb Z h$。令 $D_\mu$ 为所有余维三整代数循环乘任意阶单位根的子群。$\rho$ 为各素数主部的可除系数贝蒂读数。则
$$
 \boxed{\quad
   \Xi\in D_\mu+\ker\rho
   \ \Longleftrightarrow\
   \Xi\in D_\mu
   \ \Longleftrightarrow\
   c_i,\ a_i+b_i\ \text{在 }L/NL\text{ 中均为零，对每个 }i .
       \quad}                                                   \tag{1}
$$
若 (1) 成立，写 $a_i+b_i\equiv r_i h\bmod N A$，取
$$
                    s=\sum_i \big((a_i,h)-d r_i\big),\qquad P=p_1 h_3.
$$
这时在整群中
$$
          \boxed{\quad \Xi=s\,\epsilon_{dN}P,\qquad
              \operatorname{ord}(\Xi)=N/\gcd(N,s).\quad}          \tag{2}
$$
最低根阶由[第 16 份 (2)](./16-all-orders.md)给出，$n$ 取 (2) 中的阶。各 $r_i$ 的代表改变整数倍 $N$ 时不影响答案。

九列全像记 $\mathcal C$，则
$$
 \boxed{\quad
       \mathcal C\simeq(\mathbb Q/\mathbb Z)^{127},\qquad
       \mathcal C\cap D_\mu\simeq\mathbb Q/\mathbb Z,\qquad
       \mathcal C\cap\ker\rho=0.
       \quad}                                                   \tag{3}
$$
因此 $\mathcal C[N]$ 有 $N^{127}$ 个元素，其中 $N$ 个可由常数表给出。每个非代数的单点输入单独放在任一列时都不能化为常数。相反，两个点列按同一个非代数曲面方向相减，已无条件给出 (2)。这是一种可检验的相消，且明确了全部不可相消的独立方向。

## 二　为什么不会另有解

先在三槽都给出本原二次输入。[第 14 份第二节](./14-independent.md)逐列读回 $c_i\bmod \mathbb Z h$。另外六列都含点位置，因此完全不参与。此段使用的探针都是整周期，能从 $U$ 提升，且消去所有射影整霍奇类。在可除系数下逐个求值，若左端条件成立，所有 $c_i$ 均为 $h$ 的倍数模 $N$。

这三列其实在整群中已经为零。确实，$t_N(h)=\epsilon_N h$。由[第 15 份 (2)](./15-exact-swap.md)及 $H=0$，
$$
         h_i\Delta_{jk}=-2(p_j h_k+h_j p_k)=2(P_j-P_k).
$$
乘 $\epsilon_N$ 即零，因 $3g(P_j-P_k)=0$。这里 $P_i=p_i h_k$，见第 16 份第三节。

剩下六列。对任意 $u\in h^\perp$，用 $u_i B_{jk}$ 检测，其中 $B=\Delta-2(p1+1p)$。这是给出整提升的原始周期，因为 $(h_j+h_k)B=0$。它对任何整代数循环给零。确实，先乘 $B_{jk}$ 再沿剩余两处推前，只得到曲面上的除子类。并且
$$
     \int_{S^2}B_{jk}p_j=\int_{S^2}B_{jk}p_k=-1 .
$$
故此周期对剩余六列读到 $-(u,a_i+b_i)/N$。由于 $A$ 幺模，$h^\perp$ 为 $L$ 的整对偶，得到 (1) 中全部必要性。

## 三　实际构造出所有解

条件满足时，每个点对写成
$$
                 (p_j-p_k)t_N(a_i)_i+r_i\epsilon_N p_k h_i .
$$
由[单三槽公式](./16-all-orders.md)，第一项为 $(a_i,h)\epsilon_{dN}P_i$。第二项为 $-d r_i\epsilon_{dN}P_k$。所有常数表上的 $P_i$ 可以互换，证明 (1)、(2) 的等式。第 16 份第二节的周期给精确阶，且在可除读数下仍有同一阶。这也给出 (3) 中的单射。

具体计算群结构。六个 $L$ 坐标由 $c_i$ 和 $a_i+b_i$ 给出。另固定分裂 $A=\mathbb Z h\oplus L_0$，记 $\alpha:A\to\mathbb Z$ 为 $h$ 坐标。在任意表上取一枚整坐标
$$
        s_0=\sum_i \big((a_i,h)-d\alpha(a_i+b_i)\big).
$$
这七组坐标给 $A^9\to L^6\oplus\mathbb Z$ 的整满射。前六个分量显然能自由定值，给一个 $a_i$ 加 $f$、$b_i$ 减 $f$ 能单独把最后一项增加一，因 $(h,f)=1$。张量 $\mathbb Q/\mathbb Z$ 后仍满。由 (1)、(2)，其核恰是 $\Xi$ 的核。$6\cdot21+1=127$，得到整个 (3)。

## 四　两张整上同调商表

把 $t_N(a)$ 改为整贝蒂类 $a$，将九列的整像分别投到
$$
     Q=H^6(U,\mathbb Z)/\operatorname{cl}\mathrm{CH}^3(U),
       \qquad Q'=Q/\operatorname{im}H^6(U,\mathbb Z)_{\rm tors}.
$$
对应像均为直和因子，分别同构于
$$
                  L^6\oplus(L/g L)^3,\qquad
                  L^6\oplus\mathbb Z/d.                           \tag{4}
$$
保留六个点列时，两个 $L^6$ 都改成 $L^3$。

先读三份对角线自由坐标，选定整分裂并扣去这些列的像；再用第二节的 $u_i B_{jk}$ 读三份点对之和并同样扣去。整个操作都可在整上同调模代数商上作群同态，亦都消去原上同调挠。余下只有
$$
                        R_i(a)=a_i(p_j-p_k)
$$
型的三列，此式的 $a_i$ 表示同一个 $a$ 放到第 $i$ 处。由第 16 份的平方差恒等式，
$$
                   g R_i(a)=2(a,h)P_i\quad\text{在 }H^6(U,\mathbb Z).
$$
故在 $Q$ 中均被 $g$ 杀。

对每个 $i$，以第 13 份的双曲基 $u,w\in W$ 在其单点收缩，另两处只留 $1,h,f,p$。在 $j,k$ 的结果上取 $\psi(f\otimes h)=1,\ \psi(p\otimes1)=-1$，其余为零，结果模 $g$。此同态消去 $H H^4$，见[第 04 份第四节](./04-two-quotients.md)，且消去射影整霍奇类。后一断言因 $u\perp z,h$，在至多三个本原槽上不变量只能是成对收缩。像在开补上可由整直和分裂延拓。对 $R_i(a)$ 用 $u$ 收缩得到 $-(v,u)$；对 $\sigma_u-1$ 作用后的 $R_i(a)$ 改用 $w$ 收缩，给 $-\big(d(v,u)-\beta\big)$。另两列均为零，因其第 $i$ 处必为零次或四次。故三列所有 $L/gL$ 坐标均可整读，得第一式。

在只除去原环境挠的自由格中，所有 $P_i$ 相同，故
$$
                  d R_i(a)=(a,h)P.
$$
全部三列只由 $\sum(a,h)$ 一枚整数控制。其为 $d$ 的倍数时总和已是普通代数类。反向由第 16 份的三槽周期，在 $P$ 上读 $\pm d$，全部代数项读 $d$ 倍，因而可读 $\sum(a,h)\bmod d$，证得第二式。这里 $Q'$ 本身仍可有挠。

## 五　哪些其它循环可以并入

还可以允许输入 $t_i$ 乘任意由 $p_j,h_j h_k,\Delta_{jk}$ 生成的余维二循环，指标允许重合。$p_i t_i=0$，$h_i t_i$ 已是常数乘点。若 $i,j,k$ 互异，
$$
      h_j h_k t_i=-h_i h_j t_i-g p_j t_i
$$
由 $H=0$ 归回前表。重合对角线用
$$
        t_N(a)_i\Delta_{ij}=t_N(a)_i p_j+p_i t_N(a)_j
                       \quad\text{于 }\mathrm{CH}^4(S^2,1).
$$
在 $S^2$ 上比较次数六、权四的有限动机类即可，由 Künneth 与投影公式，两边贝蒂像相等，有限比较为同构，取整连接得到等式。

若允许任意余维二代数循环作乘子，则其**读数**仍落在上述表的像内。事实上全二次两槽的霍奇不变量由 $hh$ 与 $G$ 张成，$G$ 在 $W$ 一对双曲基上读一，故其系数为整数，余下 $hh$ 本原。另有整点位置。故任意乘子只差一个贝蒂零类。此时差项 $t_i Z_{\rm hom}$ 属于 $\ker\rho$；当 $Z_{\rm hom}$ 可被 $N$ 整除时，它确实为零。没有对任意同调平凡乘子断言这种整除性。特别 (3) 没有把整个 $S^3$ 开补上的读数核判为零。
