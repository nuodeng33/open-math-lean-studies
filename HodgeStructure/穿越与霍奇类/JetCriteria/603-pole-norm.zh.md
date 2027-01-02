# 603　全纯 de Rham 代表的单球最优值，恰由整个型别谱给出

仍取 [第 602 页](./602-pole-form.zh.md) 的 $X^n,Y,D,U$，记 $N=n+r$ 为 $U$ 的复维数。$U_R=\{\rho<R\}$。给任意 $0\le t\le2n$，定义
$$
 {\cal H}_R(\alpha)
       =\inf_{\beta}\ \sup_{U_R}|\beta|_\Omega,\qquad
          \alpha\in H^t(X,\mathbf C).
$$
其中 $\beta$ 遍历 $U_R$ 上代表 $q^\ast\alpha$ 的闭全纯 $t$ 形式。则对大 $R$ 有
$$
         {\cal H}_R(\alpha)\asymp
                          \sum_{a+b=t} R^b\|\alpha^{a,b}\| .                    \tag{1}
$$
常数对 $R,\alpha$ 一致。若右侧的非负权改为 $R^\ell$，还可在固定高嵌入上直接读出
$$
        q^\ast\alpha\ \text{由}\ H^0(Y,\Omega_Y^t(\log D)(\ell D))
                 \text{中的闭形式代表}
                    \quad\Longleftrightarrow\quad
                              \alpha\in F^{t-\ell}H^t(X,\mathbf C).
$$
此处 $\ell$ 是任意非负整数。后一式按 (1) 的下界及第 602 页的上界逐项得到。

## 一　任意档的对偶测试

固定 $a+b=t$，取 $X$ 上一枚 $(n-a,n-b)$ 型互补测试 $\theta_0$。令
$$
             \theta=\theta_0\sum_{j=0}^r(-h)^j u^{r-j}
$$
为 $Y$ 上的 $(N-a,N-b)$ 类，符号同 [第 588 页](./588-pole-affine.zh.md)。仍有 $\theta|_D=0$。取纯型代表使限制为零，再取法向原形式 $\lambda$，如 [第 586 页](./586-pole-frequency.zh.md)。

若 $b>0$，令紧支提升 $\theta_R=\theta-d(\chi\lambda)$，截断变化于 $R/2\le\rho\le3R/4$。则
$$
    \operatorname{supp}\theta_R^{N-t,N}\subset\{R/2\le\rho\le3R/4\},
                   \quad |\theta_R^{N-t,N}|_\Omega\le C R^{-b}.               \tag{2}
$$
因要保住与 $(t,0)$ 相乘的部分，全纯次数需下降 $b$。参数导数必付一次 $R^{-1}$，最多消去一枚全纯位置。另至少 $b-1$ 枚须用法向同伦的反型导数，每枚再付 $R^{-1}$。若 $b=0$，只取一份固定紧支提升，支撑在固定紧部，大小有界即可。

## 二　配对

对 $b>0$，任一允许的闭全纯代表都满足
$$
 \left|\int_X\alpha^{a,b}\theta_0\right|
         =\left|\int_{U_R}\beta\wedge\theta_R^{N-t,N}\right|
            \le C R^{-b}\int_{R/2\le\rho\le3R/4}|\beta|_\Omega\,dV_\Omega .
$$
右端环带体积一致有界，因为它可被统一有限批法向缩放盒覆盖。$b=0$ 时在固定紧部上有同一估计。取有限基得 (1) 的下界，上界来自第 602 页。事实上把左端的全域上确界改成在固定紧部与最外环带合并处的 $L^1(\Omega)$ 范数再取下确界，答案还是同阶。

(1) 对任意闭全纯形式成立，包含不从有理函数给出的代表。下一页把同一测量用到有限复解析多值关系上，避免在分歧处对反函数求导。
