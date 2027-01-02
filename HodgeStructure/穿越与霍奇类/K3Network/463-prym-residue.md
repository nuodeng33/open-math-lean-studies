# 五盖上的真正留数。让同一个单位关系同时消去十九维空间的全部两两乘积

沿 [442](./442-norm-reader.md) 的 $r_i=x_i+F(x_i,\theta_i)d_i$，可取 [451](./451-central-derivative.md) 的具体改动。仍取通常的一般参数。记
$$
                \pi:Y=Y_P=\{P(y,\theta)=0\}\longrightarrow E .
$$
缩至含 $P_*=F_x/6$ 的开部，使这张曲线光滑连通，只有简单分歧，且在所用标记 $p_i,\beta_i$ 处平展。的确一般 $F$ 的纵导数给一般平面五次，三盖可在其好值处全分歧，故这些是一般开条件。写 $L=\pi^*\mathcal L$，$\deg L=15$。伴随给
$$
             K_Y=L^4,\qquad g(Y)=31,\qquad A=L^3 .
$$
在 442 的实际底 $D_{\bf d}$ 上，$z_i=(r_i,\theta_i)$ 是 $Y$ 上九十枚有序互异点，记其和除子为 $Z_1$；$Z$ 仍专指中央典范零点族 $Z_1=\operatorname{div}_Y F$。以后只在一枚指定标记的 Zariski 邻域内作构造。

**手证。** 可取单位 $k_i$ 正则依赖全部资料，对每份 $a\in H^0(Y,A^2)$ 均有
$$
             \sum_i k_i a(z_i)=0,\qquad
              k_i|_Z=\left.\frac{\pi^*\omega}{d(F|_Y)}\right|_{z_i}.
                                                                     \tag{1}
$$

这里取 442 同一局部标架。特别对 $a=F|_Y$ 得
$$
          \sum_i k_i\,d_i^* F(x_i,\theta_i)=0,\qquad
              d_i^*=\frac{F(r_i,\theta_i)}{F(x_i,\theta_i)} ,
$$
商按 442 展开，是正则单位。用 451 的修正时 $k_i d_i^*|_Z=E_0(x_i,\theta_i)^{-2}$。这并未同时消去其它六次式在**原来** $x_i$ 的取值，只有新位置 $r_i$ 上的六次式共同满足 (1)。

## 一　沿范数核延拓特定微分

置 $M=\mathcal O_Y(Z_1) A^{-2}$，则 $\operatorname{Nm}_{Y/E} M=\mathcal O$，因为 $A^2$ 向下的范数为 $\mathcal L^{30}$ 且 $\sum\theta_i=0$。以下在相对 $\operatorname{Pic}^0(Y)$ 取范数核的恒等分量 $\mathcal P$。核在恒等截面处光滑、相对维数三十，因为先拉回再取范数是乘五。可用 $z_1$ 作为标记，在 $D_{\bf d}$ 上形成相对 Jacobian 及沿该截面刚性化的 Poincaré 丛；这一做法不要求原始五盖族先有截面。$M$ 给到 $\mathcal P$ 的截面，含所用点的邻域即可。

取 $\mathcal P$ 上的普遍度零丛 $N$。在沿原标记点的零截面附近有一份相对正则截面
$$
             \phi\in H^0(Y,K_Y\otimes N),\qquad
                  \phi|_{N=\mathcal O}=\pi^*\omega .                  \tag{2}
$$

具体看 $K_YN(z_1)$ 的相对截面。次数六十一，高次消失，形成秩三十一向量丛；在 $z_1$ 的主部给一行正则函数，在零截面整行消失，由单极点留数定理亦可见。该行对法向的一阶线性项，按留数识别，正是
$$
       H^1(\mathcal O_Y)\times H^0(K_Y)\longrightarrow\mathbf C
$$
的 Serre 配对，至多差统一非零常数。确实取变形过渡单位 $1+\epsilon m_{ij}$，一阶提升的局部差为 $m_{ij}\phi_0$，故其无极延拓障碍为该杯积。允许 $z_1$ 一枚简单极点后，主部到 $H^1(K_Y)$ 的连接为同构，正读同一障碍。

限到 $\mathcal P$，法向秩三十，配对右核为 $\mathbf C\pi^*\omega$，因对范数微分取对偶就是拉回一次式。选标架以此为首列，其余三十列主部函数生成零截面理想 $J$，由 Nakayama 即知。首列函数属于 $J^2$，故可由其余三十列以 $J$ 中系数表示。作相减即得所需 (2)，在原局部环完成，无需求幂级数。

## 二　在指定表上取留数

将 (2) 拉到 $N=M$，刚性化相差一份从底来的线丛，在局部平凡化。沿 $Z$ 用 $Z_1=\operatorname{div} F$ 识别 $M=\mathcal O$，据此将平凡化调整至相符；一枚沿 $Z$ 的单位可在局部提升为单位。

令 $H$ 为 $\mathcal O_Y(Z_1)$ 的标准截面。用
$$
                 \tau=\phi/H\ \in H^0(Y,K_Y A^{-2}(Z_1))
$$
的九十枚留数作 $k_i$。因沿 $Z$ 此式恰为 $(\pi^*\omega)/F$，各 $k_i$ 均为单位。取 $a\tau$ 的留数和即证 (1)。又沿 $Z$ 有
$$
     \frac{d(F|_Y)}{\pi^*\omega}
            =\partial F-F_x\frac{\partial P}{P_x}
            =E_0^2(1+F_x d_i)=E_0^2 d_i^* ,
$$
这里按 451 在 $P=\widehat P$ 的位置使用。故 $k_i d_i^*$ 的初值如前。

最后 $H^0(Y,A)$ 有十九维，因为 $\pi_*\mathcal O_Y=\bigoplus_{i=0}^4\mathcal L^{-i}$，取值得 $1+3+6+9=19$。求值到 $Z_1$ 单射，由次数即可知。其像在对角型 $(k_i)$ 上全迷向，因为任两截面乘积都可代入 (1)。由此具体给出三十八个双曲坐标。下一步把余下五十二维改在五盖的另一份小除子上读取。

十九维的结论针对 $(k_i)$，尚未把 $(d_i^*)$ 吸收进去。
