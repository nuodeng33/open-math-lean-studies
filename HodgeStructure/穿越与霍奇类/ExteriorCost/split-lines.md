# 约化丛分裂成任意线丛时，第一份插入迹只能由除子相乘得到

**工作手证。** 沿主册 1331。$X$ 光滑连通复射影，$p\ge1$，$P$ 为 $X\times\operatorname{Spec}\mathbb C[t]/t^2$ 上的实际丛，$N$ 为任意全局自同态。只假设
$$
                      E=P/tP=\bigoplus_{i=1}^d L_i
$$
在 $X$ 上分裂为线丛。允许不同 $L_i$ 的斜率、Hilbert 多项式完全不同，$N$ 和实际形变都不必保持这份分解。则
$$
        \boxed{\quad [t] C_p(P,N)
            \in \operatorname{span}_{\mathbb C}
                      \{[D_1]\cdots[D_p]: D_i\text{ 是 }X\text{ 上除子}\}.\quad}
                                                                    \tag{1}
$$
事实上只需以下有限张表。用 $n=N\bmod t$，$n_{ij}:L_j\to L_i$ 为其分量。取各 $c_1(L_i)^p$ 和各非零 $n_{ij}$ 的零除子每个不可约分量 $Z$ 给出的
$$
         [Z]\sum_{u+v=p-1}c_1(L_j)^u c_1(L_i)^v .
$$
若不预定这些线丛，右侧空间恰可取遍，甚至 $N=tH$ 与常值丛的直和就够，因为在特征零下极化恒等式将任意 $p$ 个除子的乘积化为各和的 $p$ 次幂。贝蒂有理的单一读数按有限表解有理方程即可。

特别，在每槽都需超越二次类的 $S^{21}$ 行列式上，这一类表示在交替原始方向的读数一律为零。这里 $S$ 是极一般双平面，$H^1(S)=0$，每个乘积上的除子类都是各槽除子类的和。即使允许有限多份丛和复线性组合，也不可能由这些分裂形状的第一项得到该行列式。尚未排除不分裂的表示。

## 一　只在最后一步对不可约除子逐个配权

选任意光滑的双数分裂，
$$
       \bar\partial_P=\bar\partial_E+t\beta,\quad N=n+tA,\qquad
       \bar\partial\beta=0,\quad \bar\partial n=0,\qquad
       \bar\partial A=n\beta-\beta n .
$$
对各 $L_i$ 选 Hermite 度量，用 Chern 联络的 $(1,0)$ 部分直和作 $\nabla$。记 $F=[\nabla,\bar\partial_E]$，对角项 $F_i$ 均为闭的纯 $(1,1)$ 形式，按共同的陈特征常数表示各 $c_1(L_i)$。以下省略这一统一常数。沿 $X$ 的 Atiyah 代表为 $F+t[\nabla,\beta]$。因 $\nabla^2=0$，有 $[\nabla,F]=0$。定义
$$
                 \Gamma_{ij}=\sum_{u+v=p-1} F_j^u F_i^v.
$$
在任意一枚谐和 $(b-p,b-p)$ 检验形式下配对，$b=\dim X$；$p>b$ 时结论显然。按同阶数的 $p!$ 倍计算，先得
$$
          \sum_i A_{ii} F_i^p+
           \sum_{i,j} n_{ij}[\nabla,\beta]_{ji}\Gamma_{ij}.
$$
由 $\partial$ 分部积分，第二项可换成
$$
                    -\sum_{i,j}\nabla n_{ij}\wedge\beta_{ji}\,\Gamma_{ij}.
                                                                    \tag{2}
$$
全程只说与谐和形式积分相等，因而可以同时丢去 $\partial$ 和 $\bar\partial$ 恰当流，不要求每个拆出的单项都给 Dolbeault 闭代表。

固定 $s=n_{ij}\ne0$。置
$$
       \eta=\partial\log\|s\|^2,\qquad
       \alpha=s\beta_{ji}=h+\bar\partial f ,
$$
其中 $h$ 是 $\bar\partial$ 闭 $(0,1)$ 形式 $\alpha$ 的谐和代表，$f$ 为光滑函数。在零除子外 $\nabla s=s\eta$，故 $\eta\wedge\alpha=\nabla s\wedge\beta_{ji}$，等式作为流仍成立，因 $\eta$ 局部可积。确可由局部 $d\log$ 形式的留数或先对除子解消后推前得到。由 Kähler 恒等式 $h$ 也 $\partial$ 闭，故 $\eta\wedge h$ 与闭的 $\Gamma_{ij}$、谐和检验形式配对为零。其余项由 $\bar\partial$ 分部积分得到
$$
        \eta\wedge\bar\partial f
              \equiv f\,\bar\partial\eta
              = f(F_i-F_j)+c f[\operatorname{div}(s)] ,              \tag{3}
$$
$c$ 为统一的非零常数。最后一步为 Poincaré–Lelong 公式，曲率项的符号亦可在零除子外直接由 $\bar\partial\nabla s=F_{L_i L_j^{-1}}s$ 检验。

在任意不可约零除子分量 $Z$ 的光滑射影解消上，$\alpha$ 拉回为零。故 $h$ 的拉回为 $\bar\partial$ 恰当式，又是某个全纯一次形式的共轭拉回，因而在解消上仍谐和，只能恒为零。于是 $f$ 拉回后全纯，在该连通适当簇上为常数。这说明 (3) 中除子流的每一不可约分量只付一个常数系数。这里没有把任意乘函数的积分流直接认作代数类。

## 二　全局对角修正恰好抵消

记每对的 $h,f$ 为 $h_{ij},f_{ij}$，$n_{ij}=0$ 时都取零。由提升箭头的对角方程，
$$
     \bar\partial A_{ii}
         =\sum_j(\alpha_{ij}-\alpha_{ji}) ,
            \qquad \sum_j(h_{ij}-h_{ji})=0 .
$$
后式因为前式的右侧是恰当形式。故
$$
                     A_{ii}-\sum_j(f_{ij}-f_{ji})
$$
是常数。现在 (2)、(3) 中的平滑余量由
$(F_i-F_j)\Gamma_{ij}=F_i^p-F_j^p$ 正好与第一项合并，得到上面这些常数乘 $F_i^p$ 之和。除子流部分已逐项得到有限表中的真循环。与全部谐和检验形式的积分相等便证明 (1)。

也可开头先对所有非零 $n_{ij}$ 的零除子同时取对数解消，在修改上重新取度量和谐和分解。此时 (3) 仅是坐标的 $d\log$ 留数公式，无须单独讨论奇异除子上的流。推回原簇，例外除子若映到余维至少二便无贡献，其余仍是原表内的除子分量；曲率幂用投影公式。
