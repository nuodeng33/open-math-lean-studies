# 审阅补充　任意局部 Artin 底上，杯积发生非分次变形仍有同一个上界

**独立手证，供核对。** 仅把中央矩阵空间作斜率分块，再逐块用放大可逆矩阵，在杯积也发生变形时有一个疑点。中央分块中被置零的交叉项在底环上可能含极大理想系数，不能当作严格为零。下面直接按环上的理想分段，绕开这一步。底环无需分次。记 $A,\mathfrak m,\mu$ 如 [ARTIN](ARTIN.md)，$D=D(A)$。只考虑包含在 $\mathfrak m$ 中的理想。由于 $\mathfrak m\ne0$，这不降低 $D$。

设 $P,Q$ 的维数为 $p,q$，中央杯积的全部标量化张成 $\mathcal L\subset \operatorname{Hom}(P,Q^*)$。在 $A$ 上给出任意一批 $q\times p$ 矩阵 $\widetilde{\mathcal L}$，化简后张成 $\mathcal L$。设 $U\subset A^p,V\subset A^q$ 相互湮灭，即 $v^{\mathsf t}\widetilde L u=0$ 对全部选定矩阵及 $u\in U,v\in V$ 成立。假定 $U,V$ 包含于各自极大理想倍中。

## 一　直接公式

列出可达值 $(\mu I,\mu K)$，其中 $IK=0$。取其凸包的东北边界，顶点依次为
$$
          (u_0,v_0),\ldots,(u_s,v_s),
          \qquad u_s=v_0=D .
$$
去掉被支配点和共线段内点。相邻差记为 $\alpha_i=u_i-u_{i-1}>0,\ \beta_i=v_{i-1}-v_i>0$。各 $\alpha_i/\beta_i$ 严格递减。定义
$$
   R_i=\min_{T\subset P}
      \big[\alpha_i(p-\dim T)+\beta_i\dim\mathcal L(T)\big].
$$
那么
$$
         \boxed{\quad \mu U+\mu V\le (p+q)D-\sum_{i=1}^s R_i.\quad}       \tag{1}
$$
在 $\widetilde{\mathcal L}$ 是常值提升时，**必有实际相互湮灭的模取等**。这也精确给出 [CUP](CUP.md) 中常值族的最大损失，最后与平凡槽总数取最小即可。任意变形只能断言上界。公式中的 $R_i$ 是矩形放大 $\operatorname{Mat}_{\beta_i,\alpha_i}(\mathcal L)$ 的非交换秩。

## 二　如何选出嵌套的实际极值理想

任意同一模的子模 $E,F$ 满足
$$
              \mu E+\mu F\le\mu(E+F)+\mu(E\cap F) .                 \tag{2}
$$
这是交、直和、和所给的短正合列模极大理想后右正合的结果。因此 $D(E)=\max_{H\subset E}\mu H$ 单调且超模。并且在每个 $E$ 中，取到 $D(E)$ 的最大子模 $E^\star$ 存在。两份取到者的和仍取到，点取最大维数即得。若 $E\subset F$，对 $E^\star,F^\star$ 应用 (2)，可知和在 $F$ 中仍取到，故 $E^\star\subset F^\star$。

理想对按前项通常包含、后项反向包含排序。满足 $IK=0$ 的对子对并和交都封闭。每个顶点选正权重 $c$ 使 $c\mu I+\mu K$ 的唯一最优值对是该顶点。从左到右可令权重严格增加。把 $\mu$ 换成 $D$ 不改最优值。若 $c<c'$，分别选 $x=(I,K),y=(I',K')$ 最优，由超模与单调性
$$
 f_c(x)+f_{c'}(y)\le f_c(x\wedge y)+f_{c'}(x\vee y),\qquad
 f_c(I,K)=cD(I)+D(K).
$$
故高权重那一份可替换为并。沿顶点依次选出嵌套对，最后把每项换为上述星号理想，得到
$$
      I_0\subseteq\cdots\subseteq I_s,\quad
      K_0\supseteq\cdots\supseteq K_s,\quad
      I_iK_i=0,\qquad \mu I_i=D(I_i)=u_i,\quad \mu K_i=D(K_i)=v_i .
$$

## 三　按理想分段，绝不假定矩阵在底环上保持分块

令
$$
      U_i=(U\cap I_i^p)+I_{i-1}^p,\quad
      V_i=(V\cap K_{i-1}^q)+K_i^q,\qquad 1\le i\le s.
$$
则 $U_i,V_i$ 对原先的每个提升矩阵仍相互湮灭。两种新增交叉项分别落在 $I_{i-1}K_{i-1}$ 和 $I_iK_i$，都严格为零。

由 (2) 先有 $\mu U\le\mu(U\cap I_s^p)$，因为 $\mu(U+I_s^p)\le pD=p u_s$。再沿每段递推
$$
 \mu(U\cap I_i^p)\le\mu(U\cap I_{i-1}^p)+\mu U_i-pu_{i-1}.
$$
起点 $\mu(U\cap I_0^p)\le p u_0$。反向对 $V$ 同样应用，得
$$
\begin{split}
 \mu U&\le p u_0+\sum_i(\mu U_i-pu_{i-1}),\\
 \mu V&\le q v_s+\sum_i(\mu V_i-qv_i).
\end{split}                                                        \tag{3}
$$

## 四　单段只需要一个单位子式

固定 $i$，省略下标写 $\alpha,\beta$。由[非交换秩的压缩判据](https://www.mat.univie.ac.at/~slc/s/s52reut.pdf)与[放大秩刻画，Derksen–Makam 引理 1.8](https://arxiv.org/pdf/1606.06701#page=3)，存在 $N>0$，使矩阵空间 $\operatorname{Mat}_{N\beta,N\alpha}(\mathcal L)$ 内有秩 $N R_i$ 的复矩阵。对矩形放大使用压缩判据时，任意源子空间各坐标投影之和记为 $T$，整矩阵空间生成的像就是 $\mathcal L(T)^\beta$，扩大源到 $T^\alpha$ 不会增大判据中的损失。由此正好得到上面的 $R_i$。

逐块任意按原提升矩阵作线性组合，得到 $A$ 上的放大矩阵。它让 $U_i^{N\alpha},V_i^{N\beta}$ 相互湮灭，且有一个 $NR_i$ 阶单位子式。换行列基后可置为 $\operatorname{diag}(1_{NR_i},H)$。$H$ 即使含高阶项也不需要消失。两边的换基保留分别包含于 $I_i$、$K_{i-1}$ 的坐标条件。

先在两边各自消去所有未配对坐标，逐坐标投影计费。每个未配对坐标的生成元数上界是 $u_i$ 或 $v_{i-1}$。剩余子模的未配对坐标全为零，于是对单位块用反向坐标旗。每个配对坐标给两个理想 $J,L$，有 $JL=0$。由该边的支撑直线
$$
       \frac{\mu J}{N\alpha}+\frac{\mu L}{N\beta}
        \le\frac{u_i}{N\alpha}+\frac{v_{i-1}}{N\beta}-\frac1N .
$$
因为边两端的第一坐标恰差 $\alpha$、第二坐标恰差 $\beta$。把第一组复制后的计数除以 $N\alpha$，第二组除以 $N\beta$，合起来每对坐标恰节省至少 $1/N$。故
$$
                 \mu U_i+\mu V_i\le p u_i+q v_{i-1}-R_i .
$$
代入 (3) 立即给出 (1)。这同时处理全部非分次变形，不用将 $A$ 先换成可能改变 Dilworth 数的伴随分次环。

## 五　常值时同时达到

挑对每个 $R_i$ 取到最小的 $T_i$。可取 $T_1\supseteq\cdots\supseteq T_s$。事实上，$T\mapsto\dim\mathcal L(T)$ 次模，$\alpha_i/\beta_i$ 递减，对两个最大化 $(\alpha_i/\beta_i)\dim T-\dim\mathcal L(T)$ 的解按第二节交换并与交即可。令 $Z_i=\mathcal L(T_i)$，也是降旗。

选适合降旗的基 $e_j$ 和 $f_k$，分别在 $P$ 和 $Q^*$ 中。记 $s(j)$ 为 $e_j$ 落入 $T_i$ 的最大编号，$t(k)$ 为 $f_k$ 落入 $Z_i$ 的最大编号，空集记零。配上对偶基 $f_k^\vee$，取
$$
       U=\bigoplus_j I_{s(j)}e_j,\qquad
       V=\bigoplus_k K_{t(k)}f_k^\vee .
$$
若中央某个矩阵第 $k,j$ 项不为零，必有 $s(j)\le t(k)$，故 $I_{s(j)}K_{t(k)}=0$。常值提升下这就是所需的全部相互湮灭。计数为
$$
      p u_0+q v_0+\sum_i
           (\alpha_i\dim T_i-\beta_i\dim Z_i)
         =(p+q)D-\sum_iR_i .
$$
每个极小生成元按 [ARTIN](ARTIN.md) 第三节放进不同槽即可在几何上实现。这里的分方向选取保证每个实际非零中央乘积的系数都严格乘零。

## 六　与斜率旗公式的对照

若中央矩阵空间斜率旗的块大小为 $(a_j,b_j)$，沿 $b_j/a_j$ 递增，$R_i=\sum_j\min(\alpha_i a_j,\beta_i b_j)$。用任一块上的权重定义
$$
                F(a,b)=\max_{IK=0}(a\mu I+b\mu K).
$$
沿东北边界向右的增量为 $a\alpha_i-b\beta_i$，其正号先出现，负号后出现，故有
$$
        F(a,b)=(a+b)D-\sum_i\min(a\alpha_i,b\beta_i).
$$
因而 (1) 恰是各块 $F(a_j,b_j)$ 之和。此处只为对照，前五节的证明本身不依赖斜率旗理论。
