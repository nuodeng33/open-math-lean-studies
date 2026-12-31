# 一份仿射方向系统中全部原类的精确像

沿用第 14 份的一般光滑 $X$、$M=2n$、很丰沛 $L$、仿射族 $F+A$，仍有两点一阶喷射条件、在 $W$ 上保持一阶喷射的条件。$Y=V(F)$ 光滑，$B=W\cap Y$ 取底层闭集，不要求任何横截性。考虑带支撑拉回
$$
    \mathsf G:H_M(W,\mathbb Q)=H_W^M(X,\mathbb Q)
             \longrightarrow H^M_B(Y,\mathbb Q)=H_{M-2}(B,\mathbb Q)
$$
其中同调对偶式只写底层有理空间。这个映射由 $Y\hookrightarrow X$ 拉回定义，等于 $Y$ 对 $W$ 的精细 Gysin 算子，允许分量过量相交。

**结论。** 设 $U\subset A$ 为 $Y_H=V(F+H)$ 光滑的参数开集，$0\in U$，$i_W:H_W^M(X)\to H^M(X)$。则
$$
 \boxed{
 \operatorname{im}\big(H^M(X,Y;\mathbb Q)^{\pi_1(U)}
                     \to H^M(X,\mathbb Q)\big)
                           =i_W(\ker\mathsf G).}                    \tag{1}
$$
对任意有理 $(n,n)$ 类 $\lambda$，右端包含它时，实际可取一个在整个 $U$ 平坦且逐点落在 $F^n$ 的复相对提升。反向只要求某份复提升在 $0$ 附近的小开片始终为 $F^n$。不要求 $W$ 光滑、不可约或各分量都不在 $Y$ 上。第 14 份已证明左端包含于 $i_WH^M_W(X)$，但未证明更强的核限制。

## 1　判别式上的零限制延到整个关联空间

置 $\mathcal Y\subset X\times A$ 为完整关联簇，$q:\mathcal Y\to X$。它在 $X\setminus W$ 上为仿射丛，在 $B$ 上是 $B\times A$，在 $W\setminus B$ 上为空。整体光滑。若 $A$ 有维数 $a$，则 $t=\dim\mathcal Y=M+a-1$。对来自左端的 $\lambda$，相对 Leray 和硬 Lefschetz 已给 $q^*\lambda|_{\mathcal Y_U}=0$。现在证明
$$
                              q^*\lambda=0\text{ 在 }\mathcal Y.     \tag{2}
$$

保留 $x\in W$ 的光滑标记点。令 $T$ 为从 $\mathcal Y$ 删去 $x$ 本身为纤维奇点的闭集之后的开部，该闭集在 $W$ 上为空，在其余部分有余维 $M$，故 $H^M(\mathcal Y)\to H^M(T)$ 单射。令
$$
   R=\{(x,H,z)\in T\times X:\ j_z^1(F+H)=0\}.
$$
它在原先 $x\notin W$ 的开部已经光滑，且是 $\operatorname{pr}_X^*J^1L$ 的正则零点。$x\in W$ 时，$T$ 对 $A$ 的投影在该点仍光滑，因 $dF_x\ne0$。可独立变化 $H$ 的方向来指定 $z$ 处的一阶喷射，再改变 $x$ 保持 $x$ 处的关联式。故 $R$ 仍光滑且为同一向量丛的正则零点，维数 $t-1$，并适当满射到 $T\setminus\mathcal Y_U$。

对 $H^{M-2}(R)$ 中任一最低权类 $\xi$，在 $x\notin W$ 部分应用第 14 份的仿射丛计算，得该限制来自 $H^{M-2}(X\times X)$。因此 $\xi$ 减掉一个从 $X\times X$ 拉回的类后，支撑在
$$
    R_B=B\times\widetilde\Delta,\qquad
    \widetilde\Delta=\{(H,z)\in A\times X:\ j_z^1(F+H)=0\}.
$$
被减掉的环境类沿 $R\to T$ 推前为零，因 $c_{M+1}(J^1L)=0$。剩余项对应 Borel–Moore 同调中 $R_B$ 给出的像。它推往 $T$ 也为零，因沿
$$
       B\times\widetilde\Delta\longrightarrow B\times A
$$
的适当推前在每次同调上为零。确实 $\dim\widetilde\Delta=a-1$，而 $A$ 的 Borel–Moore 同调仅在 $2a$ 次非零，乘上 $B$ 后用 Künneth 和推前自然性即可。这里不能因为 $R_B$ 维数变大就删掉这一项。

沿 $R\to T\setminus\mathcal Y_U$ 作最低权满射，再用第 14 份第 3 节相同的严格性，知 $W_M H^M(T)\to H^M(\mathcal Y_U)$ 单射。于是 (2) 成立。

## 2　带支撑长正合列读出核

比较 $X$ 沿 $W$ 与 $\mathcal Y$ 沿 $B\times A$ 的长正合列。两份开补集的拉回在所有次数为同构，因为后者是前者上纤维 $\mathbb A^{a-1}$ 的仿射丛。故
$$
 \ker\{H^M(X)\to H^M(\mathcal Y)\}
    =i_W \ker\{H^M_W(X)\to H^M_{B\times A}(\mathcal Y)\}.           \tag{3}
$$
逐元解释，若原类拉回为零，先用开补集同构在 $W$ 上取一原像。此原像拉回是开补集前一次的边界，再把该边界的原像经开补集同构移回并扣除即可。

零参数的纤维嵌入 $Y\to\mathcal Y$ 在带支撑上同调上给同构
$$
             H^M_{B\times A}(\mathcal Y)\longrightarrow H^M_B(Y).
$$
由带支撑对偶，这是 $B\times A$ 沿 $A$ 原点的 Gysin，它就是投影到 $B$ 的 Borel–Moore 同调 Thom 同构的逆。也可逐个取参数坐标，因 $\mathcal Y$ 在 $B\times A$ 邻域内投到 $A$ 光滑，沿每个坐标的拉回用该坐标的相对 Thom 类计算。$B$ 无须光滑。复合 $q$ 的拉回正是 $\mathsf G$。由 (2)、(3) 得 (1) 的一个包含。

## 3　反向给出真实提升

若 $\lambda\in i_W(\ker\mathsf G)$，(3) 给 $p_X^*\lambda|_{\mathcal Y}=0$，故它有一份整体相对原像
$$
            \widetilde e\in H^M(X\times A,\mathcal Y;\mathbb Q).
$$
限制到光滑参数部的各纤维，得到单值不变的相对提升。若 $\lambda$ 为霍奇类，则混合霍奇结构的严格性保证可把这个原像在复数上选入 $F^n$，各纤维拉回保持该滤过。反向用任意复提升的局部 $F^n$ 条件，由单节点小圈逐个固定它，故为单值不变。复提升的绝对像若有理，(1) 右边是有理线性映射的像，故也有有理原像。此处不要求同一提升在有理系数和 $F^n$ 内同时实现。

## 4　直接推论

* 若 $W$ 光滑且纯维 $r<M$，则 $\ker\mathsf G=0$。因为把精细截面再推入 $W$ 的结果是乘 $c_1(L)|_W$，对偶次数是 $2r-M<r$，硬 Lefschetz 给单射。
* 若 $W$ 纯维 $n$ 且没有任何分量整个包含于 $Y$，核就是把各不可约分量与 $Y$ 相交得到的有效 $(n-1)$ 维循环之间的有理线性关系。这个结论在带重数相切时也成立，因 $H_{2n-2}(B)$ 正由互异顶维分量生成。
* 因而小秩试验同时限制所能生成的几何结构。若得到的低次方程系统有光滑公共零集，非零原类就不可能通过这些检验。允许公共零集奇异是实质性的。
