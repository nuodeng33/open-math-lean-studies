# 二次切面整分拆二　对偶两份空位要用相反的基

沿[第一份](./tangent-motive-I.zh.md)，单独计算 $M$。令
$$
   \pi_a:M\to\mathbf P(V),\qquad \pi_y:M\to Q_y .
$$
$\pi_y$ 为 $\mathbf P(y^\perp)$，相对维 $2r$，相对超面为 $H$。$\pi_a$ 为主册 1764–1766 中的通用无零点族，判别式为 $Q_v$。其整群基为
$$
 \left\{H^a a_i(y):0\le a\le2r+1,\ 0\le i\le2r-1\right\}
     \quad\sqcup\quad
    \left\{T(a_j(v)),T(\eta_v),T(o_v):0\le j\le2r-1\right\}.          \tag{1}
$$
第二组的最后两项只各取一次。$T$ 取该构造中下述明确的旗标，保证反向推前系数可直接计算。

## 一　在同一张旗标上交换两边

固定极大各向同性空间 $A\subset V$。对 $v\in Q_v-\mathbf P(A)$ 定义
$$
             A(v)=(A\cap v^\perp)+\langle v\rangle .
$$
它与 $A$ 交于一张超面，因而属于相反家族。可先取定 $A$ 的家族，使 $\eta$ 在 $\mathbf P(A(v))$ 上积分为一；记后者的类为 $\lambda$。取该有理标志截面在主册 1764 第二节的旗标簇上闭包作为 $\rho$。在 $Q_v\times Q_y$ 中作为对应，$T$ 所用的部分就是
$$
            \mathcal C=\overline{\{(v,y):
                  v\notin\mathbf P(A),\ y\in\mathbf P(A(v))\}}.
$$
它含重数一，因为在稠密开部就是平面丛且旗标数据唯一。计算 $\pi_{y*}T(c)$ 时，可以先在 $Q_v\times Q_y$ 中用 $\mathcal C$ 对 $c$ 作通常对应，因 $Q_v$ 光滑，乘 $c$ 与上述推前满足投影公式。

这份对应是对称的。在两边位置都不属于 $\mathbf P(A)$ 时，写 $y=u+t v$，其中 $u\in A\cap v^\perp,\ t\ne0$。于是 $A\cap y^\perp=A\cap v^\perp$ 且 $A(y)=A(v)$。该条件涉及的开部在不可约 $\mathcal C$ 中稠密，故交换后闭包相等。因此
$$
              \pi_{y*}T(\eta_v)=1,\qquad
                              \pi_{y*}T(o_v)=\lambda .                \tag{2}
$$
第一式从第二投影的泛纤维就是 $\mathbf P(A(y))$ 计算，第二式在第一投影的任一良好闭点计算。

## 二　余下的整同构

由 $0\to y^\perp\to V\otimes\mathcal O\to\mathcal O(1)\to0$ 及射影丛公式，
$$
        \pi_{y*}\big(H^{2r+1}a_i(y)\big)=h a_i(y).
$$
故 (1) 的下列部分 $B$ 经 $\pi_{y*}$ 整同构到 $\operatorname{CH}(Q_y)$：
$$
           H^{2r+1}a_i(y)\ (0\le i<2r),\qquad T(\eta_v),T(o_v).
$$
确实它们依次给 $h a_i(y)$、$1$ 和 $\lambda$，见第一份第二节。若用 $h^r$ 替代中位的那枚 $\lambda$，这里就失去满性。

令 $A'$ 为 (1) 的剩余部分
$$
       H^a a_i(y)\ (0\le a\le2r,\ 0\le i<2r),
                    \qquad T(a_j(v))\ (0\le j<2r).
$$
任取 $\beta$ 在 $A'$ 的整张成内，置
$$
        s(\beta)=\beta-
                  (\pi_{y*}|_{\langle B\rangle})^{-1}\pi_{y*}\beta .
$$
则 $s$ 从 $\langle A'\rangle$ 到 $\ker\pi_{y*}$ 是整同构，逆为按 (1) 删除 $B$ 的坐标投影。此为分次同构，因为所有取回均按 $\pi_y$ 同样移次数。任意与 $Z$ 或其它附加光滑射影簇作积亦同。可直接由主册 1766 在乘积上的同构和射影丛公式，所有矩阵以同一组整数作用在这些 Chow 群上。这里没有用 Chow 群在各因子间的一般 Künneth 公式。

由 $\pi_y$ 的射影丛公式，$\ker\pi_{y*}$ 也可以写成 $H^a\beta(y)$，其中 $0\le a<2r$，$\beta(y)$ 取遍一组整基。最后这个上标范围比 $A'$ 里少一层。下一份将使用这两种不同的描述。
