# 同时控制排序与换层的两个符号

这里给出第二条独立的几何约束，并实际使它和[第一条](./79-log-sections.md)一起成立。记 $E=\Omega^1_{\mathbb P^2}(\log R)$，用复扩域上的平方类。取 $s\in H^0(E(k))$ 的零点如第七十九份，二十一枚简单点组成 $\Gamma$，其余均为偶长度曲线型零点，全部避开 $R$。另要求**整个留数截面**在 $R$ 上为处处偶重，且不恒为零。则必有
$$
 \boxed{[\operatorname{Nm}_\Gamma F]=[\Delta(F)],\qquad
     [\operatorname{disc}(\Gamma)]=[\operatorname{Nm}_\Gamma J_{\rm ord}].} \tag{1}
$$
如果每个简单点的线性化有重复特征值，就得到
$$
               [\operatorname{disc}(\Gamma)]=1,\qquad
               [\operatorname{Nm}_\Gamma F]=[\Delta(F)].                \tag{2}
$$
与第七十九份只控制两个符号的乘积相比，(2) 分别控制它们。对一张固定复双平面，所有二十一点的单值排列均为偶，同时能反转的层数也为偶。对带变化的六次式，翻层奇偶则恰为 K3 取向字符。

## 一　原截面和乘上六次式的截面

考察普通截面 $s'=F s\in H^0(\Omega^1_P(k+6))$。在 $R$ 外两份零概形相同，简单点的 Jacobian 为 $F^2 J_{\rm ord}$。在 $R$ 的光滑坐标 $x=F,y$ 中，设
$$                    s=A\,dx/x+B\,dy,\qquad
                       s'=A\,dx+x B\,dy.
$$
留数是 $A|_R$。在它的一枚零点处，$B$ 必为单位，因为 $s$ 无零点落在 $R$。故 $s'$ 该处的零概形就是曲线上这份留数除子，按假设只有偶长曲线型贡献。普通截面仍是正则截面。

对 $s'$ 取第七十九份同样的自对偶 Koszul 计算。此时 $\det(\Omega^1_P(k+6))\otimes K_P=\mathcal O(2k+6)$，取一半扭转 $k+3$，三项成为
$$                   \mathcal O(-k-6)\to\Omega^1_P
                                         \to\mathcal O(k+3).
$$
中间配对来自 $H^1(\Omega^1_P)$，只有一维，且直线类的平方为一。故整体留数型行列式为平方。各个偶长局部项是双曲型，简单点上求迹得到
$$                    [\operatorname{disc}(\Gamma)
                        \operatorname{Nm}_\Gamma J_{\rm ord}]=1 .
$$
同第七十九份的对数版本相除就是 (1)，而优选的重特征值条件给 (2)。这里的行列式平方结论不需要在各条双零点上额外选择局部参数。

## 二　足够的扭转确实同时实现

保留[第八十一份](./81-forty-five.md)的 $C,\alpha,\beta,D$ 以及 $\Gamma$，或者[第九十一份](./91-nonspecial.md)所构的特殊接触配置。要求 $C$ 横截 $R$，$C\cap R$ 的四十八点避开 $\ell=0$。这是一般参数的开条件。对后者可在第九十二份提升后再取一般点。继续要求 $\Gamma$ 在五次式上求值为同构，且在 $\Gamma$ 上 $\beta$ 的切向均非零。取根
$$                         \nu^2=K_C(D-\Gamma).
$$
采用
$$
            s=A^2\alpha+B\beta,\qquad k=24,\qquad
             \deg A=10,\quad\deg B=23,\quad W=\nu(9).
$$
这里 $A,B$ 是新选的乘子，不是八次曲线参数中的三次式。与第八十一份相同，在 $C$ 上指定
$$
             \sigma=t^2s_\Gamma,\qquad
                W^2=\mathcal O_C(23)(D-\Gamma),\qquad
                t\in H^0(W).
$$
这里 $\deg W=94$。先取一般 $t$，使其零点 $Y$ 互异，避开 $\Gamma,D,C\cap R$。先不指定 $A$。

在 $R$ 上另要实现
$$                    \operatorname{res}s=\rho^2,\qquad
                               \rho\in H^0(\mathcal O_R(12)).
$$
在 $C\cap R$ 上，所需的 $\rho^2$ 已由 $\sigma$ 确定。它在各点非零，因为 $\operatorname{res}\beta=-\ell/6$ 非零，且 $\sigma$ 在像线内非零。这四十八处可逐一选平方根，$\mathcal O_R(12)(-C)=\mathcal O_R(4)$ 次数二十四，大于 $2g(R)$，故可同时插值并令 $\rho$ 的其余零点互异，避开 $R\cap(\ell=0)$。

记 $K=R\cap(\ell=0)$ 为六个点。在那里 $\operatorname{res}\alpha\ne0$，否则 $\alpha,\beta$ 同在留数核内，迫使 $C$ 经过该点。现在才取 $A$，要求
$$
         A^2\alpha=\sigma\quad\text{在 }D,\qquad
          A^2\operatorname{res}\alpha=\rho^2\quad\text{在 }K .
$$
均为非零条件，逐处选平方根。十次式在 $D\cup K$ 求值满射。先在直线上插值六点，再用 $\ell$ 乘九次式校正 $D$ 即可，后者由 $(5,5)$ 完全交分解。在 $D\cup K$ 以外，被扣除的线性系没有其它基点。直线外用 $\ell$ 乘过 $D$ 的九次式。直线上可任选一个在 $K$ 消失的十阶二元式，提升后再按上法校正 $D$。故一般的 $A=0$ 光滑并可避开 $Y,\Gamma,C\cap R$ 和全部 $\rho$ 的零点。这里调整的先后次序是有用的，同时在同一张 $\rho$ 上任意指定五十四个值会留下 $H^1(\mathcal O_R(3))\ne0$ 的例外。

$B$ 的两份限制分别是
$$
       B|_C=(\sigma-A^2\alpha)/\beta,\qquad
       B|_R=(\rho^2-A^2\operatorname{res}\alpha)/
                                              \operatorname{res}\beta .
$$
它们由刚才的插值保证正则，并在 $C\cap R$ 一致。因 $H^1(P,\mathcal O(9))=0$，可共同提升到二十三次式 $B_0$。令 $B=B_0+cF H_9$，其中 $c$ 是 $C$ 的八次式。这枚九次修正对每个 $p_i\in\Gamma$ 仍能任调迹，和第八十份相比只多乘非零的 $F(p_i)$。用五次插值，任选所有重复特征值的符号。扣去这些点后的修正系仍在其余处无基点，故 $A=B=0$ 的各交点横截。它们本来就不在 $C$ 或 $R$，因为在 $A$ 与这两条曲线的交点上分别有 $\sigma\ne0$ 或 $\rho\ne0$。

于是 $s$ 在 $\Gamma$ 有二十一个简单零点，线性化有重特征值，其余零点全为长度二，均避开 $R$。长度为
$$                   21+2(94+10\cdot23)=669.
$$
$s'$ 另有 $72$ 个双零点，长度为 $669+144=813$，与 $\Omega^1_P(30)$ 的第二陈数一致。

## 三　两个符号为何仍需分别计算

所有求根、截面及相交条件都可放在有限型代数参数空间上。因而 (2) 可以直接应用于携带这些数据的支配分量的函数域。若仅在每个复点说非零数有平方根，则 (2) 没有任何单值内容。相反，在这份实际参数族上排序字符已平凡，逐点换层的乘积单独记录取向。它们不再必须作为一个乘积才能看见。

仍未得到非零的带号推前。特别是上述先取 $t,\rho,A$ 后，二十一处法向迹的正负选择还都存在。用全部选择平均仍会抹去取向。后续要保留几何上相容的分量并核验它们的上同调差。
