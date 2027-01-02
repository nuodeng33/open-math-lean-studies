# 所有奇次形式在同一份 Clifford 矩阵中可同时读出

沿主册 1824–1826，$X$ 为实维 $2n$、带实解析 Kähler 度量的紧复流形，$n\ge1$。例如可取任意光滑复射影簇和 Fubini–Study 度量。取自然 Hermite 丛
$$
                  S=\Lambda^{0,*}T^*X,\qquad \operatorname{rk}S=2^n.
$$
对实切向量 $v$，令 $c(v)$ 为其度量对偶的 $(0,1)$ 部分作外乘，减去该外乘的 Hermite 伴随，再乘 $\sqrt2$。这是实解析的斜 Hermite 算子，按 Kähler 度量约定有
$$
 c(v)c(w)+c(w)c(v)=-2g(v,w)\operatorname{Id}.
$$
这个公式由外乘与其收缩的反交换关系直接给出。令 $c$ 也表示这份取值于 $\mathfrak u(S)$ 的一形式，$F_* = c\wedge c$。取矩阵积与外积的复合。

## 一　逐点的满射

给任一 $\mathfrak u(S)$ 值二形式 $F$，取实线性箭头
$$
 \begin{aligned}
   \mathcal L_F:T^*X\otimes_{\mathbf R}\mathfrak u(S)&\to
                     \bigoplus_{a=1}^n\Lambda^{2a-1}T^*X,\\
   \mathcal L_{F,a}(\tau)
              &=\frac{(\mathrm i/2\pi)^a}{(a-1)!}
                          \operatorname{Tr}(\tau\wedge F^{a-1}).
 \end{aligned}                                                        \tag{1}
$$
各值为实，因取共轭转置后 $\tau,F$ 共给 $(-1)^a$，移过偶次并环换回原迹不再变号。

当 $F=F_*$ 时，(1) 逐点满射。取实正交标架 $e_i$，对偶 $e^i$。令 $C_i=c(e_i)$，$C_I$ 为升序字。$C_i^2=-1$ 且不同号反交换，因而
$$
         F_*^{a-1}=(2a-2)!\sum_{|I|=2a-2} C_I e^I.
$$
任一非空偶字的迹为零，因用其中一枚 $C_j$ 共轭即取负。故不同偶字两两迹正交，$\operatorname{Tr}(C_I^*C_I)=2^n$。每个偶字为 Hermite 或斜 Hermite，具体 $|I|=2a-2$ 时 $C_I^*=(-1)^{a-1} C_I$。在 $\tau$ 的一个方向 $e^j$ 上取 $C_I$ 或 $\mathrm i C_I$ 的实数倍使之斜 Hermite。其 (1) 只留 $e^j\wedge e^I$ 一项，$j\notin I$ 时系数非零。所有奇次基元均能这样得到。

故在 $F_*$ 的图的整个开邻域，存在实解析逐点右逆
$$
                  R(F)=\mathcal L_F^*
                     (\mathcal L_F\mathcal L_F^*)^{-1}.
$$
用的是实的度量伴随。无需为每个点同步选一组标架。

## 二　这一份大曲率的初始陈特征并不大

令 $\nabla$ 为 $S$ 上的 Levi-Civita 诱导联络。因度量 Kähler，联络保持复结构及外乘收缩，同时保持 $S$ 的奇偶分次。由无挠性 $d_\nabla c=0$。故
$$
      F_{\nabla+t c}=F_\nabla+t^2 c\wedge c,
         \qquad \operatorname{ch}(\nabla+t c)=\operatorname{ch}(\nabla).
                                                                    \tag{2}
$$
右边为微分形式恒等。事实上左式的曲率保持奇偶，而 $c$ 换奇偶，故 $\operatorname{Tr}(c\wedge F_{\nabla+t c}^{a-1})=0$，这里是普通迹。对联络求导并用 Bianchi 恒等式，$a$ 次陈特征的导数正是 $d\mathcal L_{F_{\nabla+t c},a}(c)$，遂得 (2)。
