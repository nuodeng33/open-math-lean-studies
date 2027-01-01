# 数值幂零与同一张旗（五）大块可以收掉，完全不用投影到小块

以下给一个不依赖母簇猜想的张量引理。$E=W\oplus C$ 为复向量空间，$a=\dim W>\dim C=c$。取
\[
           T\in\Lambda^a E\otimes\Lambda^a E^*
                              =\operatorname{End}(\Lambda^a E).
\]
设 $T$ 受只作用于 $W$ 的 $\mathrm{SL}(W)$ 固定，且在首项 $\Lambda^a W$ 上有非零对角读数。则存在一次使用**奇数**份 $T$ 的完全收缩，数值不为零。收缩只准在 $E$ 与 $E^*$ 之间作普通配对及位置置换，不准插入 $W$ 或 $C$ 的投影。

## 一、先调小块的度量

按
\[
 \Lambda^a E=\bigoplus_{j=0}^c
             \Lambda^{a-j}W\otimes\Lambda^j C
\]
分解。因 $a>c$，这些 $W$ 模互不同型。故 $T$ 按位置分块为 $\bigoplus 1\otimes T_j$，$T_0$ 为非零标量。$a=1$ 时只剩这一块，结论显然。尤其 $T$ 还被 $\mathrm{GL}(W)$ 固定。

取 $W,C$ 正交的 Hermitian 度量，在 $\mathrm{GL}(C)$ 轨道的通常闭包中取 Hilbert–Schmidt 范数极小的 $T'$。它仍有上述分块，首项未变。在 $\mathrm U(C)$ 李代数的每个方向 $Z$，极小性使
\[
                    \langle Z\cdot T',T'\rangle=0 .
\]

确实表达式纯虚，沿 $\exp(t\,\mathrm i Z)$ 取实导数定出虚部。$\mathrm U(W)$ 李代数上更直接为零，因逐个固定。两块之间的反厄米非对角矩阵作用将 $j$ 改变一，所以此式仍为零。于是式子对整个 $\mathrm U(E)$ 李代数成立。

## 二、标量相位只有一

若 $g\in\mathrm U(E)$ 满足 $gT'=\xi T'$，则 $\mathrm U(W)$ 以及 $g\mathrm U(W)g^{-1}=\mathrm U(gW)$ 都固定 $T'$。因 $a>c$，两空间有非零交。于是两群所生成闭群含有在 $W+gW$ 外正交恒等的 $\mathrm U(W+gW)$。取公共单位向量 $e$，李代数中分别有在 $e$ 与每一边任意正交于 $e$ 的向量之间的两种反厄米矩阵，以及 $\mathrm i ee^*$。线性组合在整个和空间取得这些矩阵，再取括号给全部。

因此可取一枚固定 $T'$ 的酉变换 $h$ 将 $W$ 送到 $gW$。$h^{-1}g$ 保 $W$ 及其正交补，对 $\Lambda^a W$ 的对角标量作用恒等。因这个标量非零，得 $\xi=1$。

## 三、取一个真正的奇次收缩

令 $y=T'/\|T'\|$，以第一槽线性的内积记
\[
            I_l(x)=\int_{\mathrm U(E)}
                           \langle g x,y\rangle^l\,dg .
\]
这是全纯齐次多项式，按酉群的 Zariski 稠密性对 $\mathrm{GL}(E)$ 不变。对所有充分大的整数 $l$ 有 $I_l(y)\ne0$。详言之，积分可取在紧轨道 $\mathrm U(E)y$ 上。由第二节，$\left|\langle gy,y\rangle\right|$ 只在点 $y$ 达到一。取稳定子李代数的实补空间，局部坐标下由第一节得
\[
     \langle \exp(Z)y,y\rangle
                   =1-\tfrac12\|Z\cdot y\|^2+O(\|Z\|^3).
\]
二次型正定。轨道实维为 $b$ 时，令 $Z=l^{-1/2}U$，乘 $l^{b/2}$ 后由局部高斯界支配收敛得正极限，邻域外指数小。零维时直接成立。

选足够大的奇数 $l$。于是 $I_l(T)=I_l(T')\ne0$，使用了第一节的闭包及多项式不变性。将 $I_l$ 极化，并把各外幂用交替投影从张量幂收回，一般线性群的张量不变量定理说明它是所准许完全收缩的线性组合。故至少一项非零。
