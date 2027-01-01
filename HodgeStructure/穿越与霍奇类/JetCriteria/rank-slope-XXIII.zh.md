# 只占第一层的尖点纤维，在一张实际 K3 上给出非代数复方向

**工作手证。** 有光滑复射影 K3 曲面 $S$、既约约化 Cartier 除子 $D\subset S$、$S_\varepsilon=S[\varepsilon]/\varepsilon^2$ 上完美相干层 $J$ 和自同态 $U$，满足
$$
 \mathcal I_D J=0,\qquad U^3=0,\qquad
       [\varepsilon]\, C_1(J,U)\notin A^1_\mathbb C(S).
                                                                    \tag{1}
$$
特别这里 $b=1,\ m=2,\ j=1$，横向整消去深度非常低。与光滑情形差别在于一份沿非正规支撑的**真实函数极点**。局部模型与主线尖点计算独立重合，以下核对它在 K3 的普通上同调中仍非零且不在复化代数张成内。给出的是复数方向，绝非贝蒂有理霍奇猜想的反例。

## 一　椭圆 K3 及指定纤维

取经典的十九阶 K3 模型
$$
              S:\quad y^2=x^3+t^7x+t ,
$$
表示其带截面的完备 Weierstrass 曲面的极小解消。可对照 [Artebani–Sarti–Taki，第八节](https://sarti.pages.math.cnrs.fr/home/auto11jan.pdf#page=20)。为免对模型及字符约定有疑问，直接核对如下。两系数按 $\mathcal O_{\mathbf P^1}(2)$ 的四、六次幂给出。判别式去非零常数为 $t^2(4t^{19}+27)$，有限处除零外均为简单判别点。$t=0$ 的尖点纤维在总面上光滑，因方程对 $t$ 的导数是单位。

在无穷远令 $v=t^{-1},\,X=xv^4,\,Y=yv^6$，方程为 $Y^2=X^3+vX+v^{11}$，原点有非退化二次项，只有一个 $A_1$，解消保典范。由 Weierstrass 伴随或椭圆曲面典范公式，典范为从底拉回的 $\omega_{\mathbf P^1}\otimes\mathcal O(2)$，平凡；$R^1\pi_*\mathcal O_S=\mathcal O(-2)$，故 $q=0$。于是 $S$ 是 K3，$\omega=dt\wedge dx/y$ 生成其全纯二形式。

取 $D=\pi^{-1}(0)$，正规化 $\nu:\mathbf P^1_s\to D$ 满足 $x=s^2,\ y=s^3$。尖点记 $o$，无穷处记 $\infty$。取本原十九次单位根 $\zeta$，有自同构
$$
       g:(t,x,y)\longmapsto(\zeta^6 t,\zeta^2 x,\zeta^3 y).
$$
事实上 $44\equiv6\bmod19$，方程保持，作用延至 Weierstrass 模型及其唯一极小解消。在 $D$ 上 $s\mapsto\zeta s$，在 $H^{2,0}(S)$ 上 $g^*\omega=\zeta^5\omega$。

## 二　层和幂零箭头

在正规化上取 $\mathcal O(\infty)\oplus\mathcal O$。在 $D-\{o\}$ 上，$J$ 是这份丛的常值双数延拓。在尖点附近写
$$
               R=\mathbb C[s]_{(s)},\qquad R_0=\mathbb C[s^2,s^3]_{(s^2,s^3)} .
$$

在 $o$ 的茎上置
$$
   J=\{(a,b)+\varepsilon(c,d):\ a,b,c\in R,\quad
                                           d-([s]a)/s\in R\}.
$$
$[s]a$ 表在零处的一次系数。因 $R_0$ 中各元无一次项，条件稳定于 $R_0$ 的作用，也稳定于 $\varepsilon$。这是两份正规化层及其中一份允许简单极点的直和中由一个剩余域条件截出的相干子层，故与前述光滑部取法粘合。乘 $\varepsilon$ 的像和核都是 $\varepsilon R^2$，所以 $J$ 对双数平坦，约化为 $\nu_*(\mathcal O(\infty)\oplus\mathcal O)$。压入 $S_\varepsilon$ 后仍平坦于参数，闭层为光滑面上的完美层，按局部平坦准则有有限局部自由消解。亦可注意约化在尖点为深度一的模，所以沿 $S$ 的投射维数是一。

在泛点取
$$
                        U=\begin{pmatrix}
                               0&s\\0&\varepsilon/s
                           \end{pmatrix}.
$$
它保 $J$。事实上像为 $(s b,0)+\varepsilon(s d,b/s)$，其中 $sd\in R$ 且 $[s]\left(sb\right)=b(0)$。在无穷远处从第二份线丛到第一份的 $s$ 容许一阶极点，而 $1/s$ 正则。因此它是全局箭头，$U^2$ 只在右上角有 $\varepsilon$，$U^3=0$。其双数迹为 $\varepsilon/s$。本模型也可用主册 W1354 的射影尖点三次曲线直接压入，选择相反的算子号即可得到相同的泛点系数。

## 三　带支撑类及其非零普通像

按 W1353、normal/general/165，在 $D$ 泛点，$[\varepsilon]$ 项是
$$
                    \theta=\frac1s\,\frac{dt}{t}
                      \quad\text{作为简单极点主部}.                     \tag{2}
$$
这里法坐标 $t$ 在层上恒零，故局部 Koszul 公式只有常数矩。也可在光滑开部将 $J$ 作两项 Cartier 消解，插入箭头的迹恰乘该简单极点。该主部在尖点延成 $\Omega^1_S(D)|_D$ 的截面。因为沿 $D$，$dt=2y\,dy-3x^2dx$，故
$$
                    \frac{dt}{s}=2x\,dy-3y\,dx
                                  \quad\text{在 }\Omega^1_S|_D .
$$
无穷远 $1/s$ 为正则。由带支撑群在余维一的泛点单射，(2) 的全局截面即为所算的带支撑读数。忘掉支撑后，就是正合列
$$
       0\to\Omega^1_S\to\Omega^1_S(D)
                    \to\Omega^1_S(D)|_D\to0
$$
给出的连接像。

在本例 $H^0(S,\Omega^1_S(D))=0$。确实
$$
                   j(t)=1728\frac{4t^{19}}{4t^{19}+27}
$$
非常数，在光滑一般纤维 $F$ 的 Kodaira–Spencer 类不为零。于是该处
$$
       0\to\mathcal O_F\longrightarrow\Omega^1_S|_F
                      \longrightarrow\Omega^1_F\to0
$$
是非分裂延拓。其全局截面都来自基底。故任一具有至多 $D$ 简单极点的一形式，在泛纤维上只能是从底拉回的有理微分。
将它沿零截面拉回得 $\mathbf P^1$ 上只在零处容许一个简单极点的微分，因此为零。泛纤维上的一形式随之为零，故原截面为零。这样连接单射，(2) 的普通读数非零。

## 四　交给十九阶作用检验代数性

$dt/t$ 不变，故所得非零普通类为 $\zeta^{-1}$ 特征向量。$H^2(S,\mathbb Q)$ 总维数二十二，$g$ 的非平凡有理不可约表示维数为十八。因全纯二形式的特征值也是本原十九次单位根，有理表示中恰有一份这样的不可约块。$A^1(S)_\mathbb Q$ 是 $g$ 稳定的有理子空间，不可能包含该块，因为其复化只有 $(1,1)$ 而该块含 $(2,0)$。故 $A^1(S)_\mathbb C$ 中连任一非平凡十九次特征向量都没有。这证明 (1)。

由 W1351 的末核法还可以得到一份真正的 $S_\varepsilon$ 上向量丛及整层三次零算子，仍有该读数，且 $S-D$ 上处处是满长三块。这里被 $\mathcal I_D$ 一次杀掉的是消解前的层。乘任意 $p-1$ 份射影直线后，将这份层与各根坐标中的点结构层外积，其第 $p$ 读数即原读数外乘各点类。这给每个 $p\ge1$ 的既约约化完全交与同一 $(b,m,j,a)=(1,2,1,3)$，仍为超出复化代数张成的方向，因沿射影直线推前取回原类。
