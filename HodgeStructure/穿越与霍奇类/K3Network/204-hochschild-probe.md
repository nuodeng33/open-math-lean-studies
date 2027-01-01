# 一份普通丛的自同态代数就能控制所有双数变形

这次固定的只是约化丛 $F$。允许变化自扩张类、变形后的丛及其自同态。把 [203](./203-extension-transfer.md) 的单份表示检验推广到**所有双数表示之和**。主册 1331 的全系数构造继续作输入。

令 $X$ 为光滑复射影簇，固定 $p\ge1$，写
$$
 A=\operatorname{End}_X F,\quad T=\operatorname{Ext}^1_X(F,F),\qquad
       \mathcal H_p=H^p(X,\Omega_X^p)/A^p_{\mathbb C}(X)
$$
其中分母是代数类复张成。$A$ 是普通有限维结合代数，$T$ 是其双模。给一份双数丛 $P$，闭层为 $F$，记自扩张类 $\theta\in T$。$P$ 上任一双数线性自同态 $M$，闭层记为 $a\in A$。有 $a\theta=\theta a$。

**工作定理。** 有线性映射
$$
      \Psi_F:\operatorname{HH}_1(A,T)\longrightarrow
                        \bigoplus_{p\ge1}\mathcal H_p
$$
使每个 $p$ 上均有
$$
             \Psi_{F,p}([\theta\otimes a])
                              =[w]C_p(P,M)\pmod{A^p_{\mathbb C}(X)} .  \tag{1}
$$
这里的 $\operatorname{HH}_1$ 只需有限矩阵
$$
 T\otimes A\otimes A\xrightarrow{\,b_2\,}T\otimes A
                         \xrightarrow{\,b_1\,}T,
$$
其中
$$
 b_2(\eta\otimes a\otimes b)=\eta a\otimes b-\eta\otimes ab+
                                      b\eta\otimes a,\qquad
 b_1(\eta\otimes a)=\eta a-a\eta .
$$
## 一　在任一一次循环上定义

固定 $F$ 的一份 Chern 联络，沿 $(1,0)$ 的协变微分记为 $\nabla$，沿 $(0,1)$ 的为 $d=\bar\partial$，曲率记为 $R$。省去统一 Tate 常数。对自同态值形式有
$$
 dR=\nabla R=0,\qquad
                  d\nabla u+\nabla d u=Ru-uR .
$$
用形式的总次数作乘法符号。对任一自同态值形式 $u$ 置
$$
             L(u)=\sum_{i+j=p-1}R^i(\nabla u)R^j .
$$
前式逐项消去立即给 $d L(u)+L(d u)=R^p u-u R^p$。

给 $b_1$ 的核中一份和 $\sum \eta_j\otimes a_j$。各 $\eta_j$ 取闭 $(0,1)$ 形式代表。可取光滑自同态 $h$ 使
$$
                         d h=\sum_j(a_j\eta_j-\eta_j a_j).
$$
对这份和取
$$
        \frac1{p!}\operatorname{tr}
                    \left(hR^p+\sum_j a_j L(\eta_j)\right).            \tag{2}
$$
由 $d L$ 的公式，(2) 为 $d$ 闭。换 $h$ 仅增加一份全纯自同态的普通插入迹，由 [202](./202-ordinary-transfer.md) 为代数方向。将某份 $\eta$ 换为 $\eta+d v$，同时将 $h$ 加上 $a v-v a$，上式的变化除常数外恰为 $-d\operatorname{tr}(a L(v))$。因此可对 $T$ 及所需原像分别先选线性截面，得到与这些选择无关的线性映射。

对单份几何输入，任选光滑双数标架，写全纯结构为 $d+w\theta$，并写 $M=a+w h$。全纯性正是 $d h=a\theta-\theta a$。相对曲率为 $R+w\nabla\theta$，取迹的一阶项即为 (2)。因此在取得商映射后有 (1)。

## 二　所有二边界都给出实际代数方向

对 $b_2(\eta\otimes a\otimes b)$ 可按同一代表作三次乘法，这时 (2) 可取 $h=0$。对任意全纯 $a$，按分次 Leibniz 法则及 $\nabla R=0$，有
$$
            \operatorname{tr}(a L(\eta))
                    \equiv-\operatorname{tr}(L(a)\eta)
                                      \pmod{\operatorname{im}\partial}.
$$
代入三个位置后，(2) 除阶乘外同余于
$$
              \operatorname{tr}\big((L(ab)-aL(b)-L(a)b)\eta\big).
$$
关键的交换等式是
$$
       L(ab)-aL(b)-L(a)b
           = d\sum_{i+j+k=p-2}
                       R^i(\nabla a)R^j(\nabla b)R^k .               \tag{3}
$$
$p=1$ 时右边为空。确实左边展开为
$\sum_{i+j=p-1}(R^i(\nabla a)[b,R^j]+[R^i,a]\,(\nabla b)R^j)$，
对普通交换子逐个拆幂，再用 $[R,a]=d\nabla a,\ [R,b]=d\nabla b$ 即得右边，第二个协变微分前用到的负号来自 $\nabla a$ 的总次数一。

因此二边界的 (2) 既是 $d$ 闭，又落在 $\operatorname{im} d+\operatorname{im}\partial$。减去 $d$ 正合项后由紧 Kähler 的 $\partial\bar\partial$ 引理，其 Dolbeault 类为零。至此 (1) 完成。

## 三　一次线性求解和多份表示的合并

若给定若干份双数表示，闭层不同，可全部换成同一份 $F$，取各闭层直和，在每份原表示上补入其余各闭层的常值双数丛、在补入部分自同态取零。只要所求和满足
$$
                         \sum_j c_j\theta_j\otimes a_j\in\operatorname{im} b_2 ,
$$
它的全部一次读数均代数。实际上可选取二链的形式代表，按第一节调整各个代表的 $h$，再从加总后的 $h$ 中扣去第二节二边界用的零原像。结果是一枚普通全纯自同态，因所有 $d h$ 项恰相消。对它取广义特征丛及陈类即可。贝蒂有理时用有理线性代数下降。

更一般，$\operatorname{HH}_1(A,T)$ 的维数同时限制闭层 $F$ 的所有表示能够得到的非代数方向的独立数。用主册 1331 对允许空间的一组基取双数表示后统一闭层，可以得到
$$
        \dim\operatorname{HH}_1(A,T)\ge
                 \dim V_X/(V_X\cap A^p_{\mathbb C}(X)).
$$
这不要求 $F$ 自身半稳定。没有声称每一份 $b_1$ 循环都来自一份双数丛自同态，也不能把落不到 $b_2$ 像内当作非代数性的判定。
