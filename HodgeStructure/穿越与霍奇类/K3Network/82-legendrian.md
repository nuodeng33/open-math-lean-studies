# 二十一点在正交接触空间里恰好成为二十一条秩一切向

这份手证先给任意曲线，再代入[第八十一份](./81-forty-five.md)。它把一批点从零点数据变成一个子簇的**内在切空间分解**。记 $C$ 为光滑复射影连通曲线，属 $g\ge2$，$D$ 为任意 $g+4$ 个互异固定点。取一般 $\nu\in\operatorname{Pic}^{g+1}(C)$。则
$$
           h^0(\nu)=2,\quad h^1(\nu)=0,\quad
           h^0(K_C(D)\nu^{-2})=1 .
$$
取唯一到比例的 $\eta\in H^0(K_C(D)\nu^{-2})$，作为 $\nu^{-2}$ 值的微分，它的除子为 $\Gamma-D$，$\Gamma$ 由 $g$ 个互异点组成。令
$$                  B=\mathbb C^D,\qquad (x,y)=\sum_{d\in D}x_d y_d .
$$
对每一 $d$ 取 $r_d\in\nu_d^\vee$，满足 $r_d^2=\operatorname{res}_d\eta$。将 $H^0(\nu)$ 按 $u\mapsto (r_d u(d))_d$ 映入 $B$，其像为迷向二平面 $I$，由 $\eta uv$ 的留数和为零给出。选根在有限 étale 局部进行，同改全部符号不改变像平面，$\eta$ 的比例选择也不影响此构造。

得到的局部代数映射
$$              \Phi:\operatorname{Pic}^{g+1}(C)\dashrightarrow
                                    \operatorname{OG}(2,B)               \tag{1}
$$
在选好有限标记的开部是 Legendrian 浸入，即微分单射，像与自然接触分布相切且维数等于其一半。更特别地，令 $N=I^\perp/I$，将接触分布认作 $\operatorname{Hom}(I,N)$。则
$$
       \boxed{d\Phi(T)=
         \bigoplus_{p\in\Gamma}
          \mathbb C\,\operatorname{ev}_p\otimes n_p
                      \ \subseteq I^\vee\otimes N,\qquad
       (n_p,n_{p'})=0\quad (p\ne p').}                                \tag{2}
$$
$\operatorname{ev}_p$ 是 $H^0(\nu)$ 在 $p$ 的求值线，$n_p$ 为 $N$ 中的非迷向方向，详见下文。切空间中恰好只有这 $g$ 条秩一线。特别在属二十一时，从同一个点上的切空间即可找回全部二十一条正交线及求值方向，无需事先输入标号。

## 一　一般位置

上述维数由 Riemann–Roch 和一般线丛的非特殊性给出。$K_C(D)\nu^{-2}$ 遍历全部次数 $g$ 的线丛，映射有限满。在一般处 Abel 映射 $C^{(g)}\to\operatorname{Pic}^g(C)$ 为局部同构，因为一般次数 $g$ 的线丛恰有一个截面到比例。可令 $\Gamma$ 约化并避开 $D$，且点坐标就是这份参数的局部坐标。一般 $\nu$ 无基点，因为某 $p$ 为基点迫使 $K_C\nu^{-1}(p)$ 有效，这一条件随 $p$ 变化只有维数至多 $g-1$。

还可令所有 $\operatorname{ev}_p$ 两两不同。在有序点参数上，若其中两条相同，则 $h^0(\nu(-p_i-p_j))>0$。然而次数 $g-1$ 的这份线丛的平方为
$$                     K_C(D-\Gamma-2p_i-2p_j).
$$
右边作为有序 $g$ 个点的函数支配相应 Picard 簇。它的微分只将 Abel 微分在两处各乘三，并取整体负号，故仍满秩。左边若来自有效线丛，只能落在有效除子像再平方的真闭集上。对所有点对同时排除即可。

## 二　余下的正交空间怎样由各个点给出

用 $\nu(\Gamma)$ 的截面在 $D$ 按同样加权求值。由于
$$
              \nu(\Gamma-D)=K_C\nu^{-1},\qquad
              h^0(\nu(\Gamma))=g+2 ,
$$
这个求值单射。将它与 $H^0(\nu)$ 的截面配对，在 $\Gamma$ 的简单极点被 $\eta$ 的单零抵消，故像在 $I^\perp$，按维数即为 $I^\perp$。取主部，利用 $h^1(\nu)=0$ 得
$$          N\simeq H^0(\nu(\Gamma))/H^0(\nu)
                  \simeq\bigoplus_{p\in\Gamma}\nu_p\otimes T_p C .
$$
在 $p$ 取局部坐标 $z$ 和 $\nu$ 的标架，若 $\eta=(a_p z+\cdots)\,dz$，两主部为 $u_{-1}/z,v_{-1}/z$，则在此槽的配对为 $-a_p u_{-1}v_{-1}$。这是对两份带极点的截面求总留数所得，故各槽互相正交，每槽都非退化。每条线任取一枚非零向量记为 $n_p$。

## 三　实际微分

沿一条参数微弧，用局部标架表示随动的截面 $u$、微分 $\eta$。考虑
$$                         \dot u+\frac12 \frac{\dot\eta}{\eta}\,u .       \tag{3}
$$
标架若乘以随参数变化的可逆函数，$u$ 的坐标除以此函数，$\eta$ 的坐标乘以其平方，两项导数中的多余部分精确相消。因此 (3) 是全局的 $\nu$ 值亚纯截面。$\eta$ 在 $D$ 有固定单极点，在 $\Gamma$ 有移动的单零，故 (3) 属于 $H^0(\nu(\Gamma))$。在 $D$ 乘 $r_d$ 恰是 $r_du(d)$ 的参数导数，由 $r_d^2=\operatorname{res}_d\eta$ 得到。因此微分落在 $\operatorname{Hom}(I,N)$。在移动的 $p\in\Gamma$，式 (3) 的主部恰为
$$                              -\tfrac12 u(p)\otimes\dot p .
$$
因各点速度独立，且 $\nu$ 无基点，微分单射并给出 (2)。若某个切向在至少两处速度非零，它有两枚不成比例的求值分量，秩等于二。故秩一锥的射影化精确是所说 $g$ 个点，且约化，因为在这份直和坐标中二阶子式恰给非零常数乘所有两两坐标之积。

## 四　接触性

$\operatorname{OG}(2,g+4)$ 维数 $2g+1$，自然分布是那些微分将二平面送入 $I^\perp/I$ 的方向。可直接验证其接触性。在 $B=I\oplus N\oplus I^\vee$ 的局部图中写邻近迷向面为图 $(1,A,Z-\tfrac12 A^\dagger A)$，其中 $Z:I\to I^\vee$ 反对称。分布方程为
$$                    dZ+\tfrac12(A^\dagger dA-dA^\dagger A)=0 .
$$
其外微分在中心给 $X^\dagger Y-Y^\dagger X$，是取值 $\bigwedge^2 I^\vee$ 的非退化交替型，因为 $N$ 配对非退化而 $\dim I=2$。由第三节，像确为最大维接触积分子簇。

对八次曲线，$g=21,\ |D|=25$，取 $\nu^2=K_C(D-\Gamma)$。与第八十一份的 $W$ 互为显式转换，
$$                        \nu=W(-5),\quad W^2=\mathcal O_C(15)(D-\Gamma),
                           \quad K_C=\mathcal O_C(5).
$$
所以新取的切空间用的正是已有取根数据。尚未从这些切向取得 $S^{21}$ 上非零代数类。
