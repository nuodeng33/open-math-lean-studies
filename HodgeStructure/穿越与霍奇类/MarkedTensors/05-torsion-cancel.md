# K3 上一批整留数怎样无条件消去

沿用[两张商表](./04-two-quotients.md)的 $g=2d,H,S,X,U,G,E,P,\nu,\alpha,B_0,B_1,B_2,\Pi$。没有使用 $D$ 的代数性。为在整 Chow 群计算，$p$ 取一个度一的零循环，使 $h^2=2d p$ 成立于整 Chow 群。可以取 [Beauville–Voisin 的规范点类](https://arxiv.org/abs/math/0111146)。也可只用代数闭域上曲线 Jacobian 的整除性，给 $h^2-2d[o]$ 在度零零循环中除以 $2d$。

将 $f$ 模二按权二次数二的有限比较提升，记
$$
 t=\beta_2(\widetilde f)\in\mathrm{CH}^2(S,1),\qquad
                   \epsilon=\{-1\}\in\mathbb C^\times.
$$
加法记号下有 $2t=0$，亦有 $t=2\beta_4(\widetilde f^{(4)})$。后一个等式用同一整类的相容模四约化。还有
$$
               h t=\epsilon p\quad\text{在 }\mathrm{CH}^3(S,1).
 \tag{1}
$$
确实 $h\widetilde f$ 与 $\tau_2 p$ 在权三次数四的有限比较下有相同读数，因 $(h,f)=1$。权已不小于曲面维数，这个比较是同构，取整连接即可。比较依据见[第一份第二节](./01-bockstein-pfaffian.md)。

## 一　两套输入给出同一项，差一个已知的常数表

记
$$
 \xi_\Delta=\sum_{i,M}t_i\prod_{ab\in M}\Delta_{ab},\qquad
 \xi_G=\sum_{i,M}t_i\prod_{ab\in M}G_{ab},
$$
各放法记号同前。令
$$
 O=\sum_{i,j<k,M'}p_i\,1_j h_k\prod_{ab\in M'}\Delta_{ab}
$$
为第 504 份的普通修正。下式在**整高阶 Chow 群** $\mathrm{CH}^{22}(U,1)$ 中成立
$$
        \boxed{\quad d\,j^*(\xi_\Delta-\xi_G)=\epsilon\,j^*O .\quad}   \tag{2}
$$
特别 $d$ 奇时，不用改变读数核就能把全对角线改成纯二阶对角线。这里列出的源实际由 $\beta_2(f)$ 固定。若另选只保证与 $h$ 奇配对的类，(1)、(2) 仍成立。

证明如下。乘着 $t$ 时可在其他各项上模二展开。把全部 $G$ 换成 $\Delta-p1-1p$。选择两条以上的 $p1$ 边时，对固定点位置、单位位置，两组间的配对方案含偶阶乘。于是
$$
     \xi_\Delta-\xi_G=
       \sum_{i,j,k,M'} t_i p_j1_k\prod_{ab\in M'}\Delta_{ab}
            =:R_t ,
$$
三处有序互异。置
$$
  T=d\sum_i p_i+\sum_{i<j} h_i h_j,\qquad
  C_t=\sum_{i,j<k,M'}t_i 1_j1_k\prod_{ab\in M'}\Delta_{ab}.
$$
$2T=H^2$。因 $j^*T$ 被二杀掉且 $C_t$ 可除二，$j^*(T C_t)=0$。在每个 $\Delta$ 上两端 $h$ 之和为二倍，而这两端合计的二阶项为 $d(p_a+p_b)+h_a h_b$，在对角线上等于 $4d p$，也为偶。只余三处自由位置，由 (1) 得
$$
          T C_t=d R_t+\epsilon R_\Delta +M_t ,
$$
其中 $R_\Delta$ 是指定 $p_i1_j h_k$ 后其余用 $\Delta$ 的所有有序安排，$M_t$ 是指定 $t_i h_jh_k$、$j<k$ 后其余用 $\Delta$ 的和。$t_i p_i=0$ 因落入 $\mathrm{CH}^4(S,1)=0$。

$\epsilon R_\Delta$ 是 $H$ 乘上所有 $\epsilon p_i1_j1_k$、$j<k$ 和其余 $\Delta$ 的和，在开补上消失。再以 $H$ 乘上所有 $t_i1_j h_k$、$j<k$ 和其余 $\Delta$ 的和。由 $2t=0$ 和 (1)，恰得 $M_t+\epsilon O$。开补上 $j^*M_t=\epsilon j^*O$，证明 (2)。这一步排除的是整函数表中的一整批带点项。未消掉剩下的 $\xi_G$。

## 二　开补上确切的二挠来自哪一个连接看不到的项

前一页证明
$$
       2(E+d\nu-B_2)=H(\alpha+B_0-B_1).
$$
定义完整射影乘积上的整上同调类
$$
           C_f=\sum_{i,j<k,M'} f_i1_j1_k\prod_{ab\in M'}\Delta_{ab}.
$$
则
$$
      \alpha+B_0-B_1=H C_f\bmod 2 .                              \tag{3}
$$
检查时在模二中把 $W$ 逆交型写作 $G-h f-f h$。$\alpha$ 在一处为单位，其余二十处是 $W$ 体积。偶幺模性给出体积等于 $W$ 逆交型的全部匹配之和，见[纯二次计算](./03-odd-surfaces.md)。在这里将 $G$ 换成 $\Delta-1p-p1$。至少一条 $1p$ 边时，固定 $r\ge1$ 个点和 $r+1$ 个单位的位置，挑原单位和匹配其他各点有 $(r+1)!$ 个选择，故全部消去。至少两条 $hf$ 边时也因阶乘消去。于是 $\alpha$ 只留下原单位加十条 $\Delta$，以及全部 $1_i h_j f_k$ 加九条 $\Delta$。同一理由，$B_0$ 可直接换成一枚单位加十条 $\Delta$。$B_1$ 中已有一枚点，遇到一条以上的 $1p$ 边时，指定原点与重配余边的方案数为偶，因此也可把所有 $G$ 换成 $\Delta$。这就给出 (3)，因为模二时 $H\Delta$ 在一对内给零，$h f=p$。

所有完整射影整上同调无挠，故 (3) 可以整提升成 $\alpha+B_0-B_1=H C_f+2C'$。约去二、限制到开补后得到
$$
              \Pi=j^*(T C_f).
$$
因 $C_f$ 是一次曲面输入加九份对角线，实际有权二十、次数三十八的相容有限提升。于是 $\bar\Pi$ 在权二十二次数四十二有一份**整连接严格为零**的有限动机提升
$$
               j^*(T\cdot\widetilde C_f),
       \qquad \beta_2(j^*(T\cdot\widetilde C_f))
                       =j^*(T C_t)=0 .
$$
$\Pi$ 的整阶恰为二，并且在所有 $d$ 上模二仍非零。$d$ 奇时这由[上一页第四节](./04-two-quotients.md)的读数 $d\bmod 2d$ 立即得到。$d$ 偶时，若 $\Pi$ 模二为零，弱 Lefschetz 和 Gysin 会给 $E+d\nu-B_2\in H H^{40}(X,\mathbb F_2)$，故其乘 $H$ 为零。但在 $H E$ 中先指定一处 $p$、两处 $h$、其余十八处投到 $W$，结果是 $p_i h_j h_k$ 乘十八处 $W$ 逆交型的全部匹配之和。这由完整 $H P$ 计算，单点与指定点相连的两次安排在除以二后给出一项。取九对互相正交的辛基方向知它非零。$d H\nu$ 模二为零，$HB_2$ 的每项都有至少两枚点，不贡献这个读数，矛盾。这里 $d$ 偶时只说 $\bar\Pi$ 在有限上同调非零，没说模掉代数像后仍非零。第 504 份的条件与完整射影积上的最低模数条件在这里有可实算的差异。
