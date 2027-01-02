# 去掉零系数十五　高于原簇中次的反号行与额外的一列 Tate 项

沿[第十二至十四份](./free-kernel-XIV.zh.md)。写 $m=N+q$，$q\ge1$，$\delta_m=m-d-1$。本组计算
$$
                     b=2\delta_m+k,\qquad k\le d+q-1 .
$$
即 $b\le\dim\widetilde D_m^0-d-1$。反号只指逐位全负号，系数取有理。对删掉的集合 $J$，写
$$
    r=|J|,\quad I=[m]-J,\quad u=m-r,\quad n=N-u,\quad t=k-r.
$$
故 $t+n=k-q\le d-1$。以下定义分次纯霍奇结构
$$
 \mathcal A^t=
  \begin{cases}
    H^t(S)&0\le t\le2d,\\
    \mathbf Q(-t/2)&t\ge2d+2\text{ 且 }t\text{ 偶},\\
    0&\text{其余}.
  \end{cases}
$$

## 一　所有交面

第十三份式 (1) 扩为
$$
          e_m H^{b-r}(F_J)\ \simeq\ \mathcal A^t(-\delta_m).           \tag{1}
$$
并且 $t\ge1$ 时，允许 $t+n=d$。前半份 $\mathcal A^t$ 仍按 $M_I$ 加每个删去位置的 $\eta_i$ 给出，额外一维的生成元取
$$
            E_I c^{\,t/2-d-1}\boxtimes\prod_{j\in J}\eta_j .
$$

若 $n\ge d$，则 $t<0$，且 $j=2d-t$ 满足 $j-n>d$。照第十三份第三节，在 $3u>N+1$ 时利用第十二份消去所有额外同调，其余为空交。现取 $n<d$。有
$$
                      j-2n=2d-t-2n\ge d-n>0.
$$
故 $e_I H^{2N-j}(U_I)$ 的输入就是 $H^t(S)$，因为 $\Delta_I-S$ 维数至多 $n$。$3u>N+1$ 由 $N$ 足够大保证。两遍普通项的指数和是 $N-d-1+t/2$，$V_I$ 侧不存在 $c^{u-1}$ 的多余项，因 $n-j/2<0$。若 $t\le 2d+1$，普通基仍全同。若 $t\ge2d+2$ 为偶数，$U_I$ 侧多出且只多出
$$
                x^N c^{\,t/2-d-1} E_I.
$$
确实 $N-d-1+t/2<u-1$，故 $c$ 指数许可。$U_I$ 的特殊项在此已为零，所以这枚的 $Q_V$ 像必张成 $V_I$ 的唯一特殊项，正是 (1) 所给生成元。更高的奇次自然全零。

## 二　每一枚 Gysin

令 $r\ge1$。删去 $J$ 中一枚标号，Gysin 从 $(k,r)$ 到 $(k+1,r-1)$，对应 $t$ 升二。其源取 $k\le d+q-1$，非零时 $t\ge0$，且靶满足 (1) 包含的附加档。在 (1) 的坐标中，暂略增加的 Tate 扭，未带交替号的映射为
$$
  D_{u,t}(\alpha)=
     \begin{cases}
        2h\alpha&t<2d,\\
        (-1/2)^u\int_S\alpha&t=2d,\\
        \alpha&t>2d .
     \end{cases}                                                      \tag{2}
$$
第一档如第十三份，当 $t<2d$ 时若 $t+2=2d+1$，两侧相应箭头仍为零。第二档的 $t=2d$ 使 $u>N$，故第九份式 (1) 直接适用。最后一档只是 $E_{I'}$ 的限制乘 $c$ 的幂，沿坐标除子推前就再乘一次 $c$，其中 $I'$ 为加入所删标号后的活动集。

## 三　普通边界复形留下什么

用第十四份的谱序列。在 $E_1^{-r,b+r}$ 是
$$
            \bigwedge^r\mathbf Q^m
                         \otimes\mathcal A^t(-\delta_m-r).
$$
设 $\ell(v_i)=1$，$v_i$ 为坐标向量，令 $K=\ker\ell$。第一微分向外是内乘 $\ell$ 后按 (2) 作用。向内来自 $(k-1,r+1)$，同样用 (2)。用 $\mathbf Q^m=K\oplus\mathbf Q v_m$ 分开，得
$$
 \begin{aligned}
   E_2^{-r,b+r} \simeq{}&
            \bigwedge^r K\otimes P^t(S)(-\delta_m-r)\\
            &{}\oplus \bigwedge^{r-1} K
                           \otimes T^t(S)(-\delta_m-r),                 \tag{3}\\
     P^t(S)&=H^t(S)/h H^{t-2}(S),\\
     T^t(S)&=
          \begin{cases}
              \ker(h:H^t(S)\to H^{t+2}(S)) & d\le t<2d,\\
              0 &\text{其余}.
          \end{cases}
 \end{aligned}
$$
负外次幂解释为零。第一项取的是不含 $v_m$ 的部分模掉前一档像，第二项是含 $v_m$ 的部分留下的核。$P^t$ 在 $t>d$ 时已经为零。$T^{2d}$ 之所以按零计，是因点类沿 (2) 的中间箭头不为零。上界 $k\le d+q-1<m$ 保证凡有源项时，在需用的前一层均有足够的剩余位置。以下只把 (3) 用作有理向量空间的维数上界，实际同构与混合霍奇分裂将由几何类给出。
