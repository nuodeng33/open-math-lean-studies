# R08：下界最佳常数的双侧 Schur 表示与带符号接触

**范围。** 固定 $1<p<2$，令
$$
 s=p/2,\quad t=p/(2-p)>1,\quad q=p/(p-1),\quad
 1/s=1+1/t,\quad 2/q+1/t=1.
$$
固定两个正的有限输出维数 $m,n$，允许任意有限块列数和各列任意相容有限宽度。
复矩阵，$\langle B,F\rangle=\operatorname{Re\,tr}B^*F$。
$\|\cdot\|_s$ 在半正定锥上指 $(\operatorname{tr}(\cdot)^s)^{1/s}$。
本文把全部列的最坏常数归约为**同一个**矩阵 $W$ 的两个 Schur 条件；
并给出等号时正、负接触的矩阵恒等式。仅经典推导，不使用 Davis Opposite、
任何未知的上界比较或参数扫描。**未**证明下界最佳常数恒为一。

## 1. 表示定理

给定
$$
 W=\begin{pmatrix}S&C\\ C^*&Q\end{pmatrix}\succeq0,\qquad
 H=\begin{pmatrix}a&k\\k&l\end{pmatrix}\succ0,\qquad k\ge0 ,
$$
前者按 $m,n$ 分块，后者为实标量阵。所有 $\dagger$ 只在正谱上取逆。
称 $\mathfrak S(W,H)$ 成立，若下列两组条件同时成立：

* **正侧。** 对每个 $r>a$，**存在** $G\succeq S$，满足
$$
 \|G\|_t\le r,\qquad \operatorname{ran} C\subseteq\operatorname{ran}(G-S),
 \qquad \|Q+C^*(G-S)^\dagger C\|_t\le l+\frac{k^2}{r-a}.
 \tag{+}
$$
不同 $r$ 不要求同一个 $G$。
* **负侧。** 对每个 $r\ge0$，对**所有** $G\succeq0,\ \|G\|_t\le r$，满足
$$
        \|Q-C^*(S+G)^\dagger C\|_t\le l-\frac{k^2}{a+r}.
 \tag{−}
$$
另要求把两行交换（$S,Q$ 和 $a,l$ 交换、$C$ 换成 $C^*$）后也满足 (−)。
这里 $\operatorname{ran} C\subseteq\operatorname{ran}S\subseteq\operatorname{ran}(S+G)$
由正分块自动成立，减后的矩阵半正定。$r=0$ 就是 $G=0$。

写 $C_p(T)_{ij}=\|T_{ij}\|_p$。有精确表示
$$
 \boxed{\ 
 \max_{T\ne0}\frac{\|C_p(T)\|_p^2}{\|T\|_p^2}
  =\sup_{\substack{W\succ0\\\|W\|_t=1}}
     \min_{\substack{H\succ0,\ H_{12}\ge0\\\mathfrak S(W,H)}}\|H\|_t .\ }
 \tag{1}
$$
左边在所述输出维数、任意列宽和列数上确为最大值；右边内层可取最小值，
外层仅写正定 $W$ 上的上确界。特别地，该尺寸的下界比较对所有输入成立，
当且仅当每个正定单位 $W$ 都有一个满足上述全部测试且 $\|H\|_t\le1$ 的 $H$。
不能对每个 $r$ 另换 $H$，也不能把负侧测试降成只验某一个 $G$。

## 2. 与支撑测试的等价性

此节允许 $W$ 奇异。对单个块列 $F=(F_1;F_2)$，记
$c=(c_1,c_2)^\top=(\|F_1\|_p,\|F_2\|_p)^\top$。断言 $\mathfrak S(W,H)$ 等价于
$$
  \operatorname{tr}F^*W^\dagger F\ \ge\ c^\top H^{-1}c
  \quad\text{对每个有限宽度且 }\operatorname{ran}F\subseteq\operatorname{ran}W
  \text{ 的 }F.                                                     \tag{2}
$$
这是 [L05](L05-three-ray-lower-bound.md) (2) 吸收尺度后的条件。

先设 (2)。取任意列 $D=(D_1;D_2)$，$d=(\|D_1\|_q,\|D_2\|_q)^\top$。
在 $W$ 的支撑内配方、逐块 Hölder、再对实二向量配方，得
$$
 \operatorname{tr}D^*WD
 =\max_{\operatorname{ran}F\subseteq\operatorname{ran}W}
 \{2\langle D,F\rangle-\operatorname{tr}F^*W^\dagger F\}
 \le d^\top H d
 \le r d_1^2+\left(l+\frac{k^2}{r-a}\right)d_2^2 \quad(r>a).
 \tag{3}
$$
记 $L_r=l+k^2/(r-a)$。则存在 $G,J\succeq0$，
$\|G\|_t\le r,\ \|J\|_t\le L_r$ 且 $W\preceq G\oplus J$。确实，
所有此类 $G\oplus J$ 构成紧凸集，减去半正定锥仍闭凸。
若 $W$ 不在差集中，可用某个自伴 $X$ 严格分离；由于减去整个锥，$X\succeq0$。
写 $X=DD^*$，则该差集对 $X$ 的支撑函数为
$r\|D_1D_1^*\|_{q/2}+L_r\|D_2D_2^*\|_{q/2}$，恰与 (3) 冲突。
这一步用到了任意宽度。对 $G\oplus J-W$ 配方即得 (+)：
零核先迫 $\operatorname{ran} C\subseteq\operatorname{ran}(G-S)$，
然后 $J\succeq Q+C^*(G-S)^\dagger C$。反过来此 Schur 右端本身可作 $J$。

对 (−) 写 $\Psi_G=Q-C^*(S+G)^\dagger C$。有精确等式
$$
 \operatorname{tr}B^*\Psi_G B=
 \max_{\substack{\operatorname{ran}F\subseteq\operatorname{ran}W\\
                       \operatorname{ran}F_1\subseteq\operatorname{ran}G}}
 \{2\langle B,F_2\rangle-\operatorname{tr}F^*W^\dagger F
                       -\operatorname{tr}F_1^*G^\dagger F_1\}.
 \tag{4}
$$
事实上令 $A=(S+G)^\dagger C B$。对 $(-A;B)$ 及 $A$ 分别在 $W$ 和 $G$
支撑内配方并相加即得上界；$F=W(-A;B)$ 时
$F_1=GA,\ F_2=\Psi_G B$，同时取等。由
$1/p=1/(2t)+1/2$ 及 Hölder，
$\operatorname{tr}F_1^*G^\dagger F_1\ge c_1^2/r$，
$r=0$ 时强制 $c_1=0$ 且代价零。由 (2)，(4) 至多
$$
 \sup_{c_1,c_2\in\mathbb R}
 \{2\|B\|_q c_2-c^\top H^{-1}c-c_1^2/r\}
 =\left(l-\frac{k^2}{a+r}\right)\|B\|_q^2 .
$$
对 $BB^*$ 作 Schatten 对偶，即得 (−)，换行同理。

反设 $\mathfrak S(W,H)$。正侧 $W\preceq G\oplus J$ 给
$$
     \operatorname{tr}F^*W^\dagger F
       \ge c_1^2/r+c_2^2/(l+k^2/(r-a))\qquad (r>a).                \tag{5}
$$
因为 $\operatorname{ran}W\subseteq\operatorname{ran}(G\oplus J)$，
逆二次型次序由对所有 $D$ 取
$\sup(2\langle D,F\rangle-\operatorname{tr}D^* W D)$ 得出，
无需假定两个核相同；各块再用上述 Hölder。
负侧给
$$
     \operatorname{tr}F^*W^\dagger F
       \ge c_2^2/(l-k^2/(a+r))-c_1^2/r \qquad (r>0),                 \tag{6}
$$
以及交换行版本。确实，当 $c_1>0$ 时，取
$$
       E_1=(F_1F_1^*/c_1^2)^{1/(t+1)},\quad G=rE_1 ,
$$
则 $\|E_1\|_t=1,\ \operatorname{tr}F_1^*G^\dagger F_1=c_1^2/r$；
$c_1=0$ 取 $G=0$，也允许 $r=0$。在 (4) 中代此 $F$，
用 (−) 上界左端，再对所有 $B$ 取上确界，得 (6)。

写 $j=H^{-1}c$。$k=0$ 时令 (5) 的 $r\downarrow a$ 即足。
若 $k>0,\ j_1,j_2>0$，取 $r=a+k j_2/j_1$，则 (5) 的右端为 $c^\top j$；
$j_2=0$ 或 $j_1=0$ 分别取 $r\downarrow a$ 或 $r\to\infty$。
若 $j_1<0$，则 $j_2>0$，置 $\xi=-j_1/j_2\in(0,k/a]$，
取 $r=k/\xi-a$，(6) 右端为 $c^\top j$；$r=0$ 对应 $c_1=0$。
$j_2<0$ 换行。因 $H$ 逐项非负，这已穷尽 $c\ge0,\ c\ne0$ 的全部情况。
至此 (2) 与 $\mathfrak S$ 等价。

## 3. 外层与内层的精确量词

写 $\Sigma=C_p(T)C_p(T)^\top,\ Y=TT^*$，故
$\|C_p(T)\|_p^2=\|\Sigma\|_s,\ \|T\|_p^2=\|Y\|_s$。
有
$$
 \|Y\|_s=\inf_{\substack{W\succ0\\\|W\|_t=1}}\operatorname{tr}W^{-1}Y .
 \tag{7}
$$
一边由 $T=W^{1/2}W^{-1/2}T$ 的 Hölder，
另一边由 $W=(Y+\epsilon I)^{1/(t+1)}$ 除以其 $t$ 范数后令
$\epsilon\downarrow0$。这包含 $Y$ 奇异时正定下确界不取到的可能。

归一化 $\operatorname{tr}Y=1$，则所有可达 $(Y,\Sigma)$ 恰为下述紧集的凸包：
$$
 \{(X,c(X)c(X)^\top):\ X\succeq0,\ \operatorname{tr} X=1,\
                         c_i(X)=\|X_{ii}\|_s^{1/2}\}.
$$
确实按各列 Gram 的迹分权；反向任一有限凸组合用分权后各 $X$ 的平方根拼列。
凸包在有限维紧；非零对角有正范数，$\Sigma$ 不会为零。
因此左边最大值存在。固定正定 $W$ 时，下式的最小值也存在且严格为正：
$$
        \lambda(W)=\min_{T\ne0}
           \operatorname{tr}W^{-1}Y\,/\,\|\Sigma\|_s .
$$
由 (7)，(1) 左端等于 $\sup_W 1/\lambda(W)$；
这里交换的是两个上确界，未交换极小极大次序。

固定该 $W$，取 $\lambda(W)$ 的实现，重新归一化使 $\|\Sigma\|_s=1$。
必有 $\Sigma\succ0$。否则补入 $\sqrt{\epsilon}$ 倍的某一纯轴列，
令其标量方向在 $\ker\Sigma$ 上投影非零。分子仅增加 $O(\epsilon)$，
而 $\Sigma$ 的新小特征值至少 $c\epsilon$（由二阶行列式），
大特征值不减；分母至少增加 $c'\epsilon^s$，矛盾。
于是可对任意新增列 $\sqrt{\epsilon}F$ 取右导，得到
$$
 \operatorname{tr}F^*W^{-1}F
       \ge\lambda(W)c^\top\Sigma^{s-1}c .
$$
取 $H=\lambda(W)^{-1}\Sigma^{1-s}$，
则 $\|H\|_t=\lambda(W)^{-1}$，且 $H_{12}\ge0$，
因为二阶增函数谱差商非负，$\Sigma_{12}\ge0$。这给出 (2)，
故有 $\mathfrak S(W,H)$。反向对任意满足 (2) 的 $H$ 逐列相加，
由 (7) 的 Hölder 方向得
$$
 \operatorname{tr}W^{-1}Y\ge\operatorname{tr}H^{-1}\Sigma
                         \ge\|\Sigma\|_s/\|H\|_t.
$$
故最小可能的 $\|H\|_t$ 正是 $\lambda(W)^{-1}$，(1) 得证。
此处固定 $W$ 时没有测试列值域限制；奇异 $W$ 只在 §2 和下节按实际支撑使用，
**没有**把 $W^\dagger$ 当作所有列上的逆阵。

## 4. 实际接触给出的完整矩阵等式

仍允许 $W$ 奇异。设 (2) 等号由非零 $F$ 实现，$j=H^{-1}c$，
对 $c_i>0$ 令 $E_i=(F_iF_i^*/c_i^2)^{1/(t+1)}$。假定 $k>0$。

* 若 $j_1,j_2>0$，置 $x=j_2/j_1,\ r=a+kx$。则 (+) 中的 $G$
  在该 $r$ 唯一，且
$$
            G=(a+kx)E_1,\qquad
            Q+C^*(G-S)^\dagger C=(l+k/x)E_2 .                       \tag{8}
$$
  事实上取任一可行 $G$，并取 $J=Q+C^*(G-S)^\dagger C$。
  (5) 中各块都必须在 Hölder 取等；满足范数上限的这种最优正阵唯一。
  具体地，若 $D\succeq0$、$\operatorname{ran}F_i\subseteq\operatorname{ran}D$，
  $\|D\|_t\le d$ 且 $\operatorname{tr}F_i^*D^\dagger F_i=c_i^2/d$，
  则对 $U=E_i^\dagger F_i/c_i$ 有 $\|U\|_q=1,\ UU^*=E_i^{t-1}$，
  $\langle U,F_i\rangle=c_i$。
  Cauchy 给 $\operatorname{tr}U^*DU\ge d$，故 $D=dE_i$，
  用的是 Schatten $t$ 单位球的严格凸性。即得 (8)。
* 若 $j_1<0$，置 $\xi=-j_1/j_2,\ r=k/\xi-a$。取 $G=rE_1$，
  $c_1=0$ 时取 $G=0$。则
$$
             Q-C^*(S+G)^\dagger C=(l-k\xi)E_2 .
 \tag{9}
$$
  这是 (6) 的等号：在 (4) 取
  $B=E_2^\dagger F_2/(l-k\xi)$，即给
  $\operatorname{tr}\Psi_G E_2^{t-1}=l-k\xi$，由严格凸性得 (9)。
  因而
  $W\succeq(-G)\oplus(l-k\xi)E_2$。
  $r=0$ 的原零槽不需要选择 $E_1$。另一种负号同样换行。

例如，若同时有双正和上负接触，其第二行形状分别为 $F_+,F_-$
（此处指对应的 $E_2$），则
$$
                   (l+k/x) F_+\succeq(l-k\xi)F_- .                  \tag{10}
$$
更具体地，按 [R07](R07-half-triangle-contacts.md) (3) 记双正形状为
$A,B$、斜率为 $x$，并写
$d_x=l-\operatorname{tr}Q BB^*$。在本节一般的 $a$ 下，其接触式为
$\operatorname{tr}SAA^*=a-x^2 d_x,\ \langle A,CB\rangle=k+x d_x$。
用 $W\succeq(-G)\oplus(l-k\xi)F_-$ 测试 $(-\xi A;B)$ 得
$$
 (l-k\xi)(1-\operatorname{tr}F_- BB^*)
 \ \ge\ (1+\xi x)^2 d_x
       +\xi(k-a\xi)(1-\operatorname{tr}E_1^- AA^*),                  \tag{11}
$$
最后一项在 $c_1^-=0$ 时按零处理。实际上 (8) 还给出
$W\preceq(a+kx)E_1^+\oplus(l+k/x)F_+$；
两方向都使用原来的 $W$，并不需要让不同接触的右酉规范相容。

在 L05 的最坏点中，只需把本稿的 $(W,H)$ 取为
$(\gamma W_{\rm L05},H_{\rm L05})$，或同时除以 $H_{{\rm L05},11}$，
就得到 (2) 和各实际列的等号，故 (8)–(11) 均可直接使用。
表示定理及其接触等式不包含对所有中间指数的比较证明。
