# 对任意原簇同时造一个不含一次群的光滑射影来源

取光滑连通复射影 $X$，$\dim X=n\ge2$，$A=\mathrm{Alb}(X)$，记 $q=\dim A=h^1(\mathcal O_X)$。下文循环和对应除明说外取有理系数。

**手证结论。** 可以从 $X$ 造一张光滑连通复射影 $Y$，满足 $H^1(Y,\mathbb Q)=0$，以及同一对实际代数对应
$$
       R:H^*(X)\longrightarrow H^*(Y),\qquad
       T:H^*(Y)\longrightarrow H^*(X),
       \qquad T R|_{H^i(X)}=1\quad(i\ge3).                           \tag{1}
$$
两箭头都保持上同调次数与霍奇型。$Y$ 可取维数 $(q+2)n-q$。故任何 $X$ 上余维 $p\ge2$ 的有理霍奇类都真地放进了一份零不规则度目标，并能从那里的实际循环推回。允许在同一簇上一次处理全部这些余维及全部方向。

这个构造不能单凭一次群为零推出 $Y$ 的霍奇猜想。下一页用它把普遍存在问题放到不含一次群的测试对象上，那里的一次符号与低权方向能被严格分开。

## 一　阿尔巴内塞求和的对称部分

固定一枚阿尔巴内塞映射 $a:X\to A$，令 $r=q+2$，
$$
 f:X^r\longrightarrow A,\qquad
             f(x_1,\ldots,x_r)=\sum_i a(x_i),\qquad
 \mathcal H=(Rf_*\mathcal O_{X^r})^{\mathfrak S_r}.
$$
主张
$$
               \mathcal H^0=\mathcal O_A,\qquad \mathcal H^1=0 .       \tag{2}
$$

用 $A$ 与 $\widehat A=\mathrm{Pic}^0(X)$ 间归一化 Poincaré 线丛 $\mathscr P$。以 $\Phi$ 表示 $A$ 到 $\widehat A$ 上的 Fourier–Mukai 变换。按 [Mukai，定理 2.2](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/BDBEBAC584BE15236C2D62C383A34245/S002776300001922Xa.pdf/duality-between-d-x-and-with-its-application-to-picard-sheaves.pdf#page=1)，反变换与它的复合是取负拉回再移 $[-q]$，而
$\Phi(\mathcal O_A)=\mathbb C_0[-q]$，后者也可由相反方向的原点点层变换为结构层得到。写
$$
 C=R\operatorname{pr}_{\widehat A,*}(a\times1)^*\mathscr P .
$$
因求和拉回的线丛是各份的张量积，按投影公式及相对 Künneth，
$$
                   \Phi(\mathcal H)=\operatorname{Sym}^r C .         \tag{3}
$$
右边是复形张量幂的对称群不变部分，交换两枚奇次项时带负号。特征为零，可以先在实际平坦复形中计算再取平均；求和线丛同构按原点的刚性化给定，与所有因子交换相容。

在 $\widehat A$ 上非零点的导出纤维，$C$ 无负次或零次上同调。确实非平凡代数等价于零的线丛没有非零截面，通过丰沛交数即可见。故 (3) 的导出纤维最低次数至少 $r$。用局部极小自由复形可知，(3) 在这些点的低于 $r$ 次上同调层全为零。

在原点局部环 $R_0$ 上取 $C$ 的极小自由代表
$$
                R_0 \xrightarrow{v} R_0^q \to C^2\to\cdots .
$$
存在性由复形完美及局部拆除微分中的单位元，前两秩由原点的导出纤维识别。$v$ 的 $q$ 枚分量是一组正则参数。沿任一双数方向 $\tau$ 拉回后，从常数一到 $H^1(X,\mathcal O_X)$ 的一阶连接正是该切向的 Picard 类。可直接在普遍线丛的过渡函数 $1+\epsilon b_{ij}$ 中计算，局部常数一的差正是 $\epsilon b_{ij}$，整体号不影响结论。因阿尔巴内塞的对偶同构，这个一次箭头为同构。故各分量张满极大理想模平方，$R_0$ 正则给参数结论。

## 二　只需两档的 Koszul 计算

记 $C^{\ge2}$ 为直接截掉低次项的子复形，$D=C/C^{\ge2}$ 是上述两项。以含 $C^{\ge2}$ 的位置数作下降过滤。第 $k$ 份相伴分次是
$$
                    \operatorname{Sym}^{r-k}D
                         \otimes\operatorname{Sym}^k C^{\ge2}.
$$
对 $h\ge0$，$\operatorname{Sym}^h D$ 在次数 $j$ 是 $\bigwedge^j R_0^q$，$0\le j\le\min(h,q)$。箭头为 $(h-j)\,v\wedge$，各非末端系数在复数域可逆，故是截断的上同调 Koszul 复形。特别最低可能的非零上同调次数为 $\min(h,q)$，当 $h\ge q$ 时仅有 $q$ 次的一枚剩余域。

故每个 $k\ge1$ 的分次上同调最低次数至少
$$
                         \min(r-k,q)+2k\ge q+2.
$$
这里张量另一项可用从 $2k$ 次起的自由复形计算，不需张量同调本身平坦。由短正合列，投向零号分次在至多 $q+1$ 次给同构。合并原点外的计算，(3) 在至多 $q+1$ 次的截断恰为 $\mathbb C_0[-q]$。

从 $\Phi(\mathcal H)$ 的低次截断到它的自然箭头作反变换。反变换的射影投射直像在上同调次数上不向下移动，反演中的 $[q]$ 至多使最低次数下降 $q$，故余锥最低二次。于是 $\mathcal O_A\to\mathcal H$ 在零、一次上同调层均同构，得 (2)。

## 三　取光滑射影簇及一对真正的对应

在 $A$ 的非空开部取光滑纤维 $F=f^{-1}(b)$，并让零、一次层均与纤维换底相容。映射支配性已由 (2) 给出。于是
$$
             H^0(F,\mathcal O_F)^{\mathfrak S_r}=\mathbb C,
          \qquad H^1(F,\mathcal O_F)^{\mathfrak S_r}=0.
$$
因此即便不单独证明 $F$ 连通，其有限商也连通且正规、不可约。取 $Y$ 为商的任一光滑射影解消，就有 $H^1(Y)=0$。的确全纯一形式沿 $F\dashrightarrow Y$ 在定义处拉回，平滑源上其补余维至少二，故延拓为全局不变一形式。由共轭对称该空间为零，而每个支配分量的拉回在全纯形式上单射。

用 $F\dashrightarrow Y$ 的图解消
$$
                 F\xleftarrow{\,u\,} Z\xrightarrow{\,v\,}Y
$$
并对各分量求和。$u$ 在每一分量双有理，$v$ 占优且泛有限，总次数记 $c>0$。记 $p_i:F\to X$ 为各坐标，取
$$
      R(\alpha)=c^{-1} v_*u^*\left(\sum_i p_i^*\alpha\right),
                    \qquad T_0(\beta)=u_*v^*\beta .
$$
则
$$
                      T_0 R(\alpha)=\sum_i p_i^*\alpha .             \tag{4}
$$
这里的**完整等式**可由有限商给出。商空间上的有理上同调沿 $F\to F/\mathfrak S_r$ 拉回恰为不变部分，由有限映射的真换底与不变函子正合。取和式的一份商上原像，再拉回 $Y$ 得 $\beta$，则 $v^*\beta=u^*\sum_i p_i^*\alpha$。沿 $v$ 推前除以 $c$ 后恰得 $\beta=R(\alpha)$，再沿 $u$ 推前给出 (4)。此处不假定任意双有理图都会在所有次数的上同调上给逆映射。

## 四　只保留第一个位置

在 $X$ 上取一条光滑完全交曲线 $B$。按弱 Lefschetz，$H^1(X)\to H^1(B)$ 单射，故 $B$ 在 $A$ 上的像生成 $A$，即其差生成的连通阿贝尔子簇是全体。映射
$$
       B^q\to A,\qquad (b_2,\ldots,b_{q+1})\mapsto\sum_i a(b_i)
$$
因而满且泛有限，次数记 $d_B$。

确实每加一份，像的维数都要增一，直到满为止。若不增，则上一份不可约闭像被 $B$ 上所有点差的平移保持，只可能已是全体。$q=0$ 取空积与次数一。

固定 $x_*\in X$，把 $F$ 切到
$$
      X\times B^q\times\{x_*\}\subset X^r,
$$
对应于 $X$ 到 $A$ 的映射 $x\mapsto b-a(x)-a(x_*)$ 把上段映射换底。起初把 $b$ 取一般即可使它的泛点进入泛有限且 étale 的开部。取换底中支配 $X$ 的各分量的光滑射影解消 $Z'$，记其向 $F$、$X$ 的箭头为 $h,l$。二者满足 $l=p_1h$，$l$ 泛有限总次数 $d_B$。

令 $T=d_B^{-1}l_*h^*T_0$。若 $i\ge3$，则 $h^*p_j^*\alpha=0$ 对 $j\ge2$ 成立，因为这些箭头各自通过曲线或一点。因此按 (4)，
$$
                 TR(\alpha)=d_B^{-1}l_*l^*\alpha=\alpha.
$$
这也是 (1) 在所有次数上共用同一份代数对应的原因。$R,T$ 还保持几何余级。对同次数的代数对应，可先用 Chow 移动引理使它与源端给定支撑乘目标真交，再用带支撑杯积及适当推前。于是任意 $i\ge3$ 上有
$$
                     \alpha\in N^c \iff R(\alpha)\in N^c .
$$
推回并不要求所取截面原来就避开某个未知的奇异支撑。
