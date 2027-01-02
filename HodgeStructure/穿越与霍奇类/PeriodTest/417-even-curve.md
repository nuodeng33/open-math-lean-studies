# 417　方向泛曲面上的除子只需研究一条椭圆曲线

在 [416 式 (3)](./416-even-obstruction.md) 中固定
$$
           t=d_2/d_1,\qquad k=\mathbf C(t),\qquad
           (\ell_1,\ell_2,\ell_3)=(1,t,-1-t).
$$
取 $K'=K(\sqrt{d_1},\sqrt{-q(p)})$，这是四次扩张，因平面上 $d_1$ 的两线及 $q$ 的光滑二次曲线各自给独立的奇赋值。置
$$
            x_i=p_i/\sqrt{d_1}\quad(1\le i\le3),\qquad
            x_4=\sqrt{-q(p)}/\sqrt{d_1}.
$$
则 $K'$ 正是 $k$ 上曲线 $B$ 的函数域，以 $B$ 表下式的光滑射影模型，
$$
   x_i^2=u-a_i\quad (1\le i\le3),\qquad x_4^2=-3u,\qquad
        (a_1,a_2,a_3)=\tfrac13(1+2t,-2-t,1-t).                       \tag{1}
$$
确实三份平方差给 $1,t,-1-t$，$u$ 为三份平方的平均数。反向由 $x_i$ 恢复射影位置及在所选标架下的两个平方根。四枚不同的有限分歧位置保证以上表在几何泛点仍给十六次扩张。

$K'/K$ 的两个生成元 $\alpha,\beta$ 分别在 $B$ 上同时翻四个号、只翻 $x_4$ 的号。在 (3) 上换
$$
                         T=\lambda\sqrt{d_1},\qquad
                         Y=z/\sqrt{-q(p)} .
$$
则得到 $k$ 上的固定属二曲线 $C:Y^2=\prod(1+\ell_i T^2)$。$\alpha,\beta$ 分别在 $C$ 上诱导 $\sigma:T\mapsto -T$ 和超椭圆对合 $\iota:Y\mapsto -Y$。

所以 $C_K$ 上任一 $K$ 除子，在 $K'$ 上给一枚 $k$ 态射
$$
               f:B\longrightarrow\operatorname{Pic}^{d}(C),\qquad
               f\alpha=\sigma^* f,\quad f\beta=\iota^* f .            \tag{2}
$$
这里 $d$ 为除子次数，从曲线泛点到射影 Picard 簇的映射延拓至整条曲线。

## 一　第二条椭圆曲线的变动部分为零

取两份二盖
$$
\begin{array}{ll}
 \rho:C\to E,\quad (s,\eta)=(T^2,Y),&
                      \eta^2=\prod(1+\ell_i s),\\
 \rho':C\to E',\quad (s',\eta')=(T^{-2},Y/T^3),&
                      (\eta')^2=\prod(s'+\ell_i).
\end{array}
$$
分别用无穷点为零点。第二个商的对合为 $\sigma\iota$。

任何 $B_{\bar k}\to E'_{\bar k}$ 都是常值。证明如下。将 $B$ 的一形式按 $(\pm1)^4$ 分解，非平凡字符 $I$ 只从
$$
                      v^2=\prod_{j\in I}(u-a_j),\qquad a_4=0
$$
取得。因为取此字符核的商为这份二盖，基 $\mathbf P^1$ 没有一次形式。$|I|\le2$ 不贡献，$|I|=3,4$ 恰给五条椭圆曲线。这些商的拉回遂在 Jacobian 上给同源分解。

五条中每条与 $E'$ 均不同源。若包含 $1,3$，看 $t=0$ 两处相遇。若包含 $1,2$，看 $t=-1$。若两种都不含，只可能为 $\{2,3,4\}$，看 $t=\infty$，用 $u/t$ 作坐标。每次都是四枚分支位置中恰两枚一次相遇，三元指标的第四分支为无穷远。其局部单值为无穷阶，因为两根整扭给出非分离消失圈上的两次 Dehn 扭转。$E'$ 的三根在 $0,-1$ 均互异，在无穷远经 $s'/t$、$\eta'/t^{3/2}$ 换元后也互异，局部单值均有限。两条椭圆曲线若在几何泛点同源，在有限换底后其有理一次局部系统应同构，不可能。因此五条均不能贡献，断言得证。

将 $f$ 相对于任一几何基点取差，值在 $\operatorname{Pic}^0(C)$。此差经 $\rho'_*$ 必为零。故在该差上
$$
                         0=(\rho')^*\rho'_*=1+(\sigma\iota)^*=1-\sigma^* .
$$
又 $\alpha$ 在 $B$ 上有不动点，即 $u=\infty$ 以上的点，该处分歧惯性正是同时换号。取此点作基点，由 (2) 即得整个 $f$ 被 $\sigma^*$ 固定。

## 二　不变 Picard 类的精确形式

记 $P_\pm=(0,\pm1)\in C$，$P=(0,1)\in E$，以椭圆曲线上的点也表示减去原点后的零次类。则
$$
      P_++P_-\sim\rho^*[\infty],\qquad
                          2P_+\sim\rho^*[P].
$$
第一式用 $T$，第二式用二盖分歧。几何上每份 $\sigma$ 不变的类有一份不变除子代表，按 [414 第三节](./414-cone-integral.md) 的二阶 Hilbert 90 即得。轨道或为 $\rho$ 的一份完整纤维，或为 $P_\pm$ 之一。每份次数 $d$ 的不变类故有唯一表达
$$
                           d[P_+]+\rho^* M,\qquad M\in E .
$$
唯一性可看 $\rho_*\mathcal O_C=\mathcal O_E\oplus L^{-1}$，后项次数 $-1$，非平凡次数零线丛拉回仍无截面。故 $\rho^*$ 在几何点单射，特征零下给到像的同构。于是 $M$ 的取法沿 (2) 给 $k$ 态射。

记 $B_0=B/\langle\alpha\rangle$，$\beta$ 的剩余作用仍记 $\beta$。综合 (2) 及 $[P_-]-[P_+]=-\rho^*P$，得到
$$
             f=d[P_+]+\rho^* M,\qquad M:B_0\to E,\qquad
                             M\beta=-M-dP .                           \tag{3}
$$
这里 $M$ 及等式均定义在 $k$ 上，使用了整份次数 $d$，没有预先假定 $d$ 偶。
