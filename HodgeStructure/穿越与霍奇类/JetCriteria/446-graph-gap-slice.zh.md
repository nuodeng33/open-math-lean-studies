# 446　移动一张陈类表并逐刀控制体积

取光滑射影簇 $X,S,Y$，各带固定 Kähler 度量。令 $e=\dim S$，$b=\dim X$。对任一紧闭有向实 $2b$ 维光滑流形 $P$ 和光滑映射
$$
                   \gamma=(u,v):P\longrightarrow X\times Y
$$
定义相对于 $M\omega_X+\omega_Y$ 的参数化超额
$$
      \mathscr E_M(\gamma)=
                 \int_P \big(J_{2b}(\gamma)\,dV_P-
                        \gamma^*(M\omega_X+\omega_Y)^b/b!\big).
$$
$M\ge1$。第一项是参数化体积，按绝对重数，所用的源度量任意。保留第二项的符号。若 $\gamma$ 为图，这就是图的体积减去校准积分。

在 $S\times X$ 取一份代数上同调类 $z$，余维 $c$，设 $b+e\ge c$。对给定 $\gamma$，要检测 $S\times Y$ 上的同调类
$$
       L_z(\gamma)=(1_S\times v)_*
        \left((1_S\times u)^*z\ \cap [S\times P]\right).                       \tag{1}
$$
它只依赖 $\gamma_*[P]$。事实上任一测试类同 (1) 的配对，可在 $S\times X\times Y$ 上用两项拉回再对 $[S]\times\gamma_*[P]$ 计算。

## 一　只用全局生成丛上的整测试

有理代数类 $z$ 可写成有限张整表的有理组合。每张表先取一份射影空间积 $A$，$h=\dim A$，再在 $S\times X\times A$ 取全局生成丛 $G$，秩 $c+h$，用
$$
                         z_0=\operatorname{pr}_{S X,*} c_{c+h}(G).
$$
理由如下。子簇结构层在其余维上的 Chern 特征即基本类，由光滑底上的有限局部自由消解化为向量丛 Chern 特征。充分正扭后全局生成，再乘回负线丛的指数，取余维 $c$ 只须全局生成丛陈类的乘积。对其中 $c_i(U)$，取 $u_0=\operatorname{rank}U$，在额外 $\mathbf P^{u_0-i}$ 上使用 $U(1)$ 的顶陈类。按射影空间积分即得 $c_i(U)$。每份各用一组位置再取直和即得陈述。仅需上同调等式。以下对这张整表独立操作，暂时不合并带正负号的有理系数。

令 $W$ 为生成 $G$ 的有限维复截面空间，在其中取一固定有界球的均匀概率。对 $s\in W$ 考虑
$$
             P_s=\{(x,z',a)\in S\times P\times A:s(x,u(z'),a)=0\}.
$$
对几乎每个 $s$ 这是紧闭光滑流形，或空。因为对截面参数微分满，应用参数横截性。按法丛拉回的复定向及源定向给 $P_s$ 定向。令
$$
                    w_s:P_s\to S\times Y,\qquad (x,z',a)\mapsto(x,v(z')) .
$$
则 $(w_s)_*[P_s]$ 属于 (1) 用 $z_0$ 所得的**同一份**整同调类。只需复丛中一般光滑横截截面的零点代表顶陈类，再沿 $A$ 积分。映射 $u,v$ 无须全纯。

## 二　积分估计

有常数 $C$ 只依赖各固定度量、整表与所选截面球，使
$$
                 \mathbb E_s\mathscr E_1(w_s)
                          \le C M^{e-c}\mathscr E_M(\gamma).                    \tag{2}
$$
尤其常数不依赖 $P,\gamma,M$。左边在 $S\times Y$ 上用固定度量。以下核对每一个尺度和余面积因子。

先在 $S\times X\times A\times Y$ 上用
$$
                     M(\omega_S+\omega_X+\omega_A)+\omega_Y ,
$$
令 $\Xi$ 为源 $S\times P\times A$ 上有向单位体积向量经 $(x,z',a)\mapsto(x,u(z'),a,v(z'))$ 微分送出的简单向量。积分其超额得到
$$
            M^{e+h}\operatorname{vol}(S)\operatorname{vol}(A)
                            \mathscr E_M(\gamma).
$$
因为 $S,A$ 两份都是正定向完整复因子，乘积次序变化只交换实偶维块。

记 $r=c+h$。在底 $S\times X\times A$ 上取有限张有相对紧闭片的标架开部及非负分割单位，使每张标架由 $W$ 的一份 $r$ 维复子空间提供。把 $s$ 的系数写成 $(b_1,\ldots,b_r,\eta)$，用该局部标架的截面条件即
$$
                    b_i=\varphi_i(x,u(z'),a;\eta),\qquad 1\le i\le r .
$$
固定 $\eta$ 时，$\varphi_i$ 是底上的全纯函数。在固定片与参数球上各微分范数按原底度量统一有界，故按上述放大度量至多 $C_0/\sqrt M$。参数密度经固定线性换基仍有界且支持有界。不存在依赖 $\gamma$ 的密度因子。

先固定 $\eta$，在 $S\times P\times A$ 上对实 $2r$ 维值函数 $(\varphi_i(x,u(z'),a;\eta))$ 作余面积公式。按各 $b_i$ 的实部再虚部记录法方向。在任一满秩点，核的有向单位向量乘这个余面积 Jacobian，再由上述映射推过微分，正是
$$
 \left(\bigwedge_{i=1}^r
       \big(d\operatorname{Re}\varphi_i\wedge d\operatorname{Im}\varphi_i\big)\right)
                                 \mathbin{\lrcorner}\Xi .
$$
这是拉回余形式与推前多向量的自然性。截面零式 $b-\varphi$ 给的负号在每一复维都是实二维，故与上面方向相同。非满秩点 Jacobian 与收缩均为零。即使 $\gamma$ 降秩，等式仍成立。

随后到 $S\times Y$ 的投影是复线性收缩。用 [445](./445-graph-gap-linear.zh.md) 的两条不等式及正倍齐次性，上述切片的推前超额乘余面积 Jacobian 至多
$$
                             C_0^{2r} M^{-r} e(\Xi).
$$
先对 $b$ 积分，再对有界的 $\eta$ 积分，使用参数密度上界及分割单位，得到 (2)，因为 $e+h-r=e-c$。此处未将单一切片的参数化体积误估为余面积 Jacobian 的倒数，也不需要预设各个 $\gamma$ 统一 Lipschitz。
