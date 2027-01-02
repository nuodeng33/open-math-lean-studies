# Chow 变换 I　奇异参数空间上的二次类、交上同调与帽积

手证，系数为有理数。此处独立处理标准关联循环，不用任何 Chow 反演断言。

## 一　一般的二次类

设 \(M\) 为不可约复射影簇，\(m=\dim M\)，
\(f:B\to M\) 为射影双有理解消。允许在光滑开部再作修改。
写 \(a:H^\bullet(M)\to IH^\bullet(M)\) 为自然映射，
\(u\) 为很丰沛类。若 \(\gamma\in H^2(M)\)，则

\[
 \gamma\cap[M]=0
 \quad\Longleftrightarrow\quad a\gamma=0
 \quad\Longleftrightarrow\quad f^*\gamma=0
 \quad\Longleftrightarrow\quad \gamma\in W_1H^2(M).
 \tag{1}
\]

特别是这里不假定 \(M\) 正规、是有理同调流形或存在小解消。

所用外引为 de Cataldo–Migliorini 的
[Hodge-theoretic aspects of the decomposition theorem, Thms. 3.1.1, 3.2.1](https://arxiv.org/pdf/0710.2708#page=15)
及 [The Hodge theory of algebraic maps, Thm. 2.2.3](https://arxiv.org/pdf/math/0306030#page=13)。
前者给后两个等价和保持霍奇结构的分裂单射
\(g:IH^\bullet(M)\hookrightarrow H^\bullet(B)\)，满足 \(ga=f^*\)。
对偶图给互补次数上配对相同。来自导出范畴的映射与普通上同调的作用相容。
若要求解消在整个光滑处同构，可先用任一此种解消和共同支配，再用光滑簇间双有理拉回单射。

\(f^*\gamma=0\) 蕴含帽积零，由投影公式。反向在 \(m=0,1\) 直接成立。
设 \(m\ge2\)。在 \(A=\operatorname{im}(a:H^2\to IH^2)\) 上考虑型
\[
 B_u(a\gamma,a\gamma')=
 \langle a\gamma,u^{m-2}a\gamma'\rangle_{IH}
 =\int_B f^*(\gamma\gamma'u^{m-2})
 =\int_M\gamma\gamma'u^{m-2}.
 \tag{2}
\]
这是配对公式，未在 \(IH\) 中使用任意两类的乘法。
由硬 Lefschetz，\(IH^2=\mathbf Q\,au\oplus P^2\)，两项正交，
第二项为 \(u^{m-1}\) 的核。\(A\) 为纯子霍奇结构并含第一项，故
\(A=\mathbf Q\,au\oplus(A\cap P^2)\)。第一项配对为正。
第二项上由奇异射影簇的霍奇–黎曼关系，\(B_u\) 除整体符号外为极化，
限制在任一子霍奇结构仍非退化。若 \(\gamma\cap[M]=0\)，则 (2) 对所有
\(\gamma'\) 为零，遂得 \(a\gamma=0\)。

只需有理 \((1,1)\) 时还可明确取两次测试。若 \(f^*\gamma\) 保型，
则 \(a\gamma\) 保型。先试 \(\int_M\gamma u^{m-1}\)，若零则 \(a\gamma\)
已本原，此时 \(\int_M\gamma^2u^{m-2}\) 非零或 \(a\gamma=0\)。
这里的“保型”指属于 \((1,1)\)。


## 二　关联循环的下降

令 \(X\) 光滑射影，维 \(n\)，\(1\le q\le n\)，\(r=q-1\)。
给定 \(M\to C_r(X)\) 的代数族，以下按参数记录的有效循环取重数。
把泛点的循环按各整分支及其重数闭包为 \(\Gamma\subset M\times X\)
上的加权循环。这里泛点在 \(\mathbf C(M)\) 上取，几何分支按轨道合并，重数在每条轨道上相同。

可选 \(B\to M\) 如上，使每一泛点分支的约化闭子概形延为平坦族
\(Z_i\subset B\times X\)。取到各 Hilbert 概形的有理图的联合闭包再解消即可。
若各重数为 \(m_i\)，则 \(\sum m_i[Z_{i,b}]_r\) 在每个复点 \(b\)
正是 \(f(b)\) 所记的循环。这里 \([\,]_r\) 仅取 \(r\) 维基本循环。
这是平坦族的 Hilbert–Chow 映射在光滑底的性质，亦可在过 \(b\)、泛点落原开集的曲线上用平坦特化和 Chow 概形分离性。
写 \(\Gamma_B=\sum m_i[Z_i]\)，有 \((f\times1)_*\Gamma_B=\Gamma\)。

给 \(\alpha\in H^{2q}(X)\)，定义
\[
 \beta=(\operatorname{pr}_B)_*
   \big([\Gamma_B]\cup\operatorname{pr}_X^*\alpha\big)\in H^2(B).
 \tag{3}
\]
\(\Gamma_B\) 的余维为 \(n-r\)。若 \(\alpha\) 为霍奇类，\(\beta\) 为 \((1,1)\)。

对任一光滑射影 \(A\to B\)，(3) 的拉回正由换底族同式给出。
把该映射分解为图与光滑投影，图的精细拉回用 \(Z_i\) 对 \(B\) 的平坦性，故没有超额项。
若 \(A\) 上两份去 \(B\) 的箭头在 \(M\) 上一致，它们换底后的加权顶维循环相同。
因平坦，全部顶维支都支配 \(A\) 的相应分量，且由泛点循环确定。
故两份 \(\beta\) 的拉回相同。

用 [Deligne, Théorie de Hodge III, Prop. 8.2.5](https://www.numdam.org/item/PMIHES_1974__44__5_0.pdf#page=36) 于 \(B\to M\)。
\(H^2(M)\to H^2(B)\rightrightarrows H^2(B\times_M B)\) 为等化子正合。
两箭头在 \(\beta\) 上的差经纤维积逐分量解消后消失，故在 \(W_1\) 内，
但差映射源 \(H^2(B)\) 纯权二，严格性给差本身为零。于是存在
\(\gamma\in H^2(M)\) 使 \(f^*\gamma=\beta\)，唯一至 \(W_1\)。
更换解消由共同支配不改此商类。若另有通常上同调变换且与光滑换底相容，所得必为此商类。

因而未解消参数空间上的同调变换
\[
 w_M(\alpha)=(\operatorname{pr}_M)_*
  (\operatorname{pr}_X^*\alpha\cap[\Gamma])
  = f_*(\beta\cap[B])=\gamma\cap[M]\in H_{2m-2}(M)
 \tag{4}
\]
非零，当且仅当 (3) 非零，也当且仅当由下降定义的 \(a\gamma\in IH^2(M)\) 非零。
若另有落在 \(H^2(M)\) 的混合霍奇结构态射
\(H^{2q}(X)(q-1)\to H^2(M)\) 给出上述拉回，则其像同样由 (4) 忠实检测。
最后一步用源纯权二，不把任意选取的 \(\gamma\) 当成这样的态射。

同一证明适合非有效的有限个加权关联族之差。
若仅对支集赋重数一，原族在合并分量后的重数兼容性需另查，下一份给出无需此兼容性的方向。
