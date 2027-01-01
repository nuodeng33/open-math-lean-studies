# 每一档只有一个二次周期秩要检验，第一档是一枚正实数的平方

本页把 [404](./404-independent.md) 的检验写成逐项收敛的数。仍不使用任何新周期猜想或新超越性公告。固定一档 $w$ 及 $h=h_w>0$。对 $1\le a\le w-1$ 与每个 [401](./401-full-level.md) 中归一化一级特征形式 $f$，置
$$
               P_{af}=\mathrm i^{a+1}\int_0^\infty f(\mathrm i y)y^a\,dy .
$$
两端均由尖点消失及模代换指数收敛。明确取**有理**线性秩
$$
    R_w=
     \dim_{\mathbf Q}\operatorname{span}_{\mathbf Q}
       \left\{\left(P_{af}P_{bg}\right)_{(f,g)}
                     :1\le a,b\le w-1\right\},
$$
式中各向量在 $\mathbf C^{h^2}$ 中。则
$$
  \dim_{\mathbf Q}\operatorname{End}_{\mathbf Q\text{-HS}}D_w
            =4h^2-R_w,\qquad
     \mathcal H(w)\ \Longleftrightarrow\ R_w=4h^2-h.
 \tag{1}
$$
因此 $4h^2-h-R_w$ 恰是两份同权测试的有理霍奇类模有理代数类的维数。

## 一　为什么这里全是有理 Betti 行

按 [Eichler–Shimura，Fütterer II 定理 6.3、命题 6.4](https://www.mathi.uni-heidelberg.de/~mfuetterer/texts/diss_fuetterer.pdf#page=143)，在满级曲线一枚连通分支上可把顶档向量取为
$$
                     \omega_f=f(z)(zX+Y)^w\,dz .
$$
此处只选顶档的复基，故吸收共同非零常数。从所引命题的 $\Gamma_1$ 情形拉回 $\Gamma(N)$ 即得此式。由满级标架变更置换所有分支，一级不变量由这一分支的限制唯一决定。

在 $0$ 至 $\mathrm i\infty$ 的虚轴线上，取对偶有理系数，读 $X^aY^{w-a}$ 的系数除以 $\binom wa$。该读数是 $D_w$ 上的有理 Betti 行。确实两端幺幂的不变线分别由 $Y^w,X^w$ 张成，所选对偶系数均杀之，故在对偶空间分别属于小圈单值减一的像。截短虚轴，在两端加绕尖点一圈的局部系数链，所需系数通过对应有理线性方程解得，使合链闭。沿虚轴平移截断位置而保留绕圈标记，所得类不变。以各端标准尖点坐标取等高小圈，附加积分随高度趋于无穷而消失，因为局部多项式增长被尖点的指数衰减压掉。故此行作用在所选顶档基向量上正为 $P_{af}$。

这些行张满整个有理对偶。设 $\omega$ 是上述形式及其共轭的复线性组合，所有行读数为零。写 $I(x,y)$ 为 $\omega$ 从 $x$ 到 $y$ 的向量积分，端点允许有理尖点。于是
$$
                    I(0,\infty)=cX^w+bY^w .
$$
$\mathrm{SL}_2(\mathbf Z)$ 等变，且 $S:z\mapsto-1/z$ 互换两端，故 $b=-c$。对有理尖点 $x=p/q$（互素）记 $v_x=(pX+qY)^w$，按同一约定处理无穷。因 $w$ 偶，符号无歧义。对任一对 Farey 相邻尖点，由同一等变性有
$$
                         I(x,y)=c(v_y-v_x).
$$
任两尖点由有限连分数路径相连，沿路积分相加仍得此式；在公共尖点取极限合法，因任意两条所用边在尖点标架下只差有界水平距离，连接短弧的积分趋零。于是群一余圈
$\gamma\mapsto I(\infty,\gamma\infty)$ 为余边界。把基点改成上半平面的点亦只差余边界，由 Eichler–Shimura 得原类为零。这证明行的张满性。

## 二　精确读数

在 $D_w$ 的有理双线性型空间中，向每一对顶档向量求值。由上节其有理像维数即 $R_w$。其核自动也杀每一对底档向量，因型为有理。只有两端两型，故核恰为取值于 $\mathbf Q(-w-1)$ 的 Hodge 双线性型空间。用非退化中次交型识别即得 (1)。

当第二大槽数 $10\le L\le13$ 时，404 只需 $w=10$ 的一项。此时 $h=1$，唯一的形式是
$\Delta(z)=q\prod_{n\ge1}(1-q^n)^{24}$，$q=\exp(2\pi\mathrm i z)$。取
$$
 r=\frac{\int_0^\infty y^4\Delta(\mathrm i y)\,dy}
          {\int_0^\infty y^5\Delta(\mathrm i y)\,dy}>0 .
$$
正性由乘积看出。$a=4,5$ 两行一虚一实均非零，已是有理对偶的基。故
$$
 R_{10}=\dim_{\mathbf Q}\operatorname{span}_{\mathbf Q}
             (1,\mathrm i r,-r^2),\qquad
 \mathrm{HC}\left(\prod_a X_a\right)
            \quad\Longleftrightarrow\quad r^2\notin\mathbf Q .
$$
若平方有理，额外的一份有理霍奇型可直接取第四行的平方加 $r^2$ 倍第五行的平方。它非零且对称，而 402 的实际型只有交替配对，故该情形将给真正反例。若平方无理，即能用 403–404 给所有上述独立参数产品作出实际代表。此处没有用近似数判定有理性。
