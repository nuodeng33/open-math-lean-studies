# 同时切许多高次方程，参数允许丢掉任意固定数目的切向量

取光滑连通复射影 $X$，$\dim X=m$，$H$ 很丰沛。给定 $1\le r<m$，$c_0\ge0$ 固定，$D=m-r$。设 $T$ 光滑准射影，
$$
 \varphi:T\longrightarrow V=\bigoplus_{i=1}^r H^0(X,H^{d_i})
$$
为代数态射，其每一点的微分余核维数至多 $c_0$。设所给方程在每个参数都切出光滑预期维数的完全交，族记为 $\mathscr C_T\subset X\times T$。则对所有 $d_i$ 共同充分大，
$$
     H^j(X\times T,\mathscr C_T;\mathbb Q)=0\qquad(0\le j\le2D).
                                                               \tag{1}
$$
只按 $\min d_i$ 给界，允许全部次数相等。此为下页所需的 Nori 型引理的手证，并不主张这项输入首创。可参 [Nori 原论文](https://webusers.imj-prg.fr/~claire.voisin/Articlesweb/nori.pdf)、[Otwinowska 第 1.3.3、1.4.3 节](https://arxiv.org/pdf/math/0403150#page=9) 及 [Nagel 关于完全交的说明](https://nagel49.perso.math.cnrs.fr/murreproc3.pdf#page=1)。以下只需固定的切向量亏损，因而可直接从完整切空间逐个删向量。

## 1　只需检验固定纤维上的核

记 $\mathscr K_p$ 为 $X\times T$ 上普通 $p$ 形式限制到 $\mathscr C_T$ 上普通 $p$ 形式的核，$K_p(t)$ 为该核限到 $X\times\{t\}$。因族光滑到底，被限项对底平坦，故取核与此次限制相容。将证
$$
                     H^q(X,K_p(t))=0
                    \quad(0\le q\le D,\ 0\le p\le 2D).              \tag{2}
$$
这一消失通过适当换底及 Leray 给出 $H^q(X\times T,\mathscr K_p)=0$ 于同一范围。相对 de Rham 复形可用 $\mathscr K_\bullet$，从微分次数 $\lfloor j/2\rfloor$ 开始的截断在总次数 $j$ 消失，因为 $j-\lfloor j/2\rfloor\le D$。真正霍奇滤过包含在普通截断给的滤过里。这可对两个光滑开的匹配光滑正规交叉紧化用对数复形的映射锥，再限制回开部；也见上述 Otwinowska 第 0.1 节。故相对群的 $F^{\lfloor j/2\rfloor}$ 为零。相对群权至少 $j-1$，有理纯分次的复共轭对称遂给 (1)。$j=0$ 时截断本身就是全复形。

## 2　完整切空间

先设 $d\varphi(t)$ 满射。记 $L_i=H^{d_i}$，$L=\bigoplus L_i$，
$$
 0\longrightarrow M\longrightarrow T_tT\otimes\mathcal O_X
                    \longrightarrow L\longrightarrow0 .
$$
末箭头由切向变分后取值给出。故 $M$ 是各完整求值核 $M_i$ 加一份平凡丛。记 $C=\mathscr C_t$。总空间微分在该纤维上有正合列
$$
 0\longrightarrow\Omega_X^1|_C\longrightarrow
        \Omega^1_{\mathscr C_T}|_C\longrightarrow M^\vee|_C\to0 .
$$
确实，完整的余法向箭头投到参数微分正是上述满射的对偶，纤维上单射。按来自 $X$ 的微分份数过滤外幂，环境到截面的限制在每个伴次上都满。故 $K_p(t)$ 各伴次为 $\Omega_X^i\otimes K'_a$，$i+a=p$，其中
$$
 K'_a=\ker\left[\bigwedge^a T_t^*T\otimes\mathcal O_X
                            \longrightarrow\bigwedge^a M^\vee|_C\right].
$$
先除以 $L^\vee$ 再限到 $C$，使这些 $K'_a$ 进一步分成两种项。

* 至少用一个 $L^\vee$ 的外幂项，其伴次为
$L_J^{-1}\otimes\bigwedge^{a-|J|}M^\vee$，其中 $J$ 非空，$L_J=\bigotimes_{i\in J}L_i$。
* $\mathcal I_C\otimes\bigwedge^a M^\vee$。用正则列消解理想，第 $-j$ 项由 $L_J^{-1}\otimes\bigwedge^a M^\vee$ 构成，$|J|=j+1$，故 $0\le j\le r-1$。

所以只需对非空 $J$ 及任意固定有限范围的 $i,a$ 证明
$$
    H^q(X,\Omega_X^i\otimes L_J^{-1}\otimes\bigwedge^a M^\vee)=0
                                               \qquad(q<m).
$$
理想项最多把所需次数提高 $r-1$，仍有 $D+r-1=m-1$。由 Serre 对偶和特征零下的外幂直和分解，只需
$$
 H^{q'}\big(X,\Omega_X^{m-i}\otimes L_J\otimes
                      M_{i_1}\otimes\cdots\otimes M_{i_s}\big)=0
                                               \qquad(q'>0).
$$
在 $X^{s+1}$ 上，以第零坐标为底，令第 $j$ 个其它坐标与第零坐标相等的理想层为 $\mathcal I_{0j}$。对
$$
   (\Omega_X^{m-i}\otimes L_J)\boxtimes L_{i_1}\boxtimes\cdots
            \boxtimes L_{i_s}\quad\text{再张量}\quad
                 \bigotimes_{j=1}^s\mathcal I_{0j}
$$
向第零坐标推前。每份对角理想对第零坐标平坦，分别扭转推前恰是各求值核，且正次推前为零。逐个用平坦换底及投影公式，得到上式所需的张量丛且无高次推前。在积上各坐标扭数均至少 $\min d_i$，固定层的多次 Serre 消失即得所求。这份消失也可把固定层推到射影空间的积，逐项用有限长分裂丛消解及 Künneth 得到。平凡丛的秩虽未固定，只增加重数，不改变所需界。

## 3　依次补一个不在像内的方向

若实际余核维数 $c>0$，在参数旁添一个变量 $u$，把方程改为 $\varphi(t')+uG$，其中 $G$ 不在原切映射像内。新的族仍在所考察纤维旁光滑，微分余核降为 $c-1$。原族和总环境均是新者中的 $u=0$ 光滑超曲面，核比较给
$$
          0\to K_p(t)\xrightarrow{du\wedge\,}
              K^{\rm new}_{p+1}(t,0)\longrightarrow K_{p+1}(t)\to0 .
$$
可分别对环境和截面的余法向列作外幂，纵向限制满，再取核。对 $c$ 归纳，在每个 $c$ 里从 $q=0$ 起归纳。所要消失介于 $H^{q-1}(K_{p+1}(t))$ 和 $H^q(K^{\rm new}_{p+1}(t,0))$ 的两个零之间。有限归纳只用完整切空间中 $p\le2D+D+c_0$ 的范围。因此第 2 节预先取统一大次数即可，证得 (2)。

在各方程只给射影值时，局部取仿射代表会最多再丢失 $r$ 个方向。下文给出的是仿射系数对，只在参数 $s_i\in\mathbb P^1$ 上选图，固定 $s$ 时向全部方程的线性映射满，不发生额外损失。
