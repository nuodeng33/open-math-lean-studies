# 纯一次半差的低槽变动和最高槽消元

接[半差补充](HALF-DIFFERENCE.md)。若 \(Y,M\) 有界、\(\|N\|\to\infty\) 且 \([N]\to[X]\)，在 \(\tau\ne0\) 处能沿原标签补齐整张水平面。在一般 \(\Xi\) 上，故此标签水平。

## 1　按系数统一尺度

记 \(H=N_1\)，可逐项作任意小原源扰动，保留所有给定极限并使 \(q r\ne0\)。设
\[
 \epsilon=\max_{2\le i\le12}|N_i/H|^{1/(i-1)}\to0,\qquad
 P=\epsilon N(X/\epsilon)/H
   =X+A X^2+B X^3+C X^4+E X^5+K X^6+G X^7+jX^8+F X^9+D X^{10}+Q X^{12}.
\]
这里 \(A,B,C,E,D,j\) 都是 P 的系数，原八次旗记 \(D_0\)。抽子列取极限，P 的一次以上系数最大模为一。必有
\[
                         H^2\epsilon^{13}\gtrsim 1.
\]
否则在一条子列上 \((N^2)_i=H^2\epsilon^{i-2}(P^2)_i\to0\ (i\ge15)\)，故 \(M-S\to0\)，且 \(\tau\to0\)。记
\[
             W=\epsilon^2(rT+sD_0)(X/\epsilon)/(2H^2).
\]
W 有界，其在 \(3,5,\ldots,12\) 槽的系数和 \((P^2)_i/2\) 相差 \(O(1/(H^2\epsilon^{i-2}))=o(1)\)。同样 \((P^2)_{13},(P^2)_{14}\to0\)。以下只在列的极限上写代数等式，末节另行说明。

## 2　六个原图方向

模掉 \(1,X,X^2,X^4\)，在 \(3,5,6\) 三槽考虑下列向量
\[
                       P X^2,\quad P X^4,\quad P X,\quad P,\quad W,\quad PW .       \tag{1}
\]
它们均为实际可用的一阶方向。前三项及末项由自由半差变动产生，另外两项用读出。确实在每个尺度上，P 和 W 都在缩放后的 \(D_0,T\) 与 \(X,X^2,X^4\) 的张成空间中，且无常数项。变 N 和变读出各自独立，不动 M 和旗。

若 (1) 在极限秩三，沿列用有界系数解出只在这三槽的六次分量为一、余二为零的组合。准确地，在归一目标 \(\epsilon^2 Y(X/\epsilon)/H^2\) 中用相应导数解线性方程，因半差平方带 \(-2\) 系数，调整相应倍数即可。对任意实 t，取改变量为该组方向乘 \(\delta=t/(H^2\epsilon^4)\)。回原坐标，线性项只保留六次的 t，七次以上都趋零。二阶项只来自半差平方，在可见槽至多
\(O(H^2\epsilon\delta^2)=O(1/(H^2\epsilon^7))=o(1)\)。
半差改变量相对 H 趋零。故可同标任移六次，再用前页 §1 的 \(PX^2,PX^4\) 平移原则（那里的 P 指原系数范数归一极限）任移三、五次。

设反之秩不足三。前两项在三、五次槽给可逆矩阵，唯一把六次系数定为一的消去形式是
\[
                    L(V)=V_6-A V_5+(AB-C)V_3 .
\]
依次作用于 (1) 后四项得
\[
 E=2AC-A^2 B,\qquad K=AE-AB^2+CB,\qquad
 E+B^2/2-AC=0,\qquad C+2AB-A^3=0.                                      \tag{2}
\]

## 3　高槽的闭方程

以 \(R=W_{12},\ X_0=W_{10},\ Y_0=W_9,\ S_0=W_7\) 记四个系数。逐次卷积给出
\[
\begin{aligned}
 0&=D+AF+Bj+CG+EK,\\
 0&=Q+BD+CF+Ej+KG,\\
 0&=AQ+CD+EF+Kj+G^2/2,\\
 R&=AD+BF+Cj+EG+K^2/2,\\
 X_0&=F+Aj+BG+CK+E^2/2,\\
 Y_0&=j+AG+BK+CE,\qquad S_0=K+AE+BC .
\end{aligned}                                                                  \tag{3}
\]
首三行对应 11、13、14 次。七、九、十、十二次只有同一个十二次旗方向，且 \(g=2df-xf-yd+z\)，故
\[
 QX_0=RD,\quad QY_0=RF,\quad QS_0=RG,\qquad
 DY_0=FX_0,\quad GY_0=FS_0,\qquad QG=2DF.                                  \tag{4}
\]
最后一式在移动列上尚有 \(x\epsilon^2,y\epsilon^3,z\epsilon^5\) 乘有界量的误差。


## 4　非零二次系数的消元

若 \(A\ne0\)，把每个 P 系数 \(P_i\) 除以 \(A^{i-1}\)，相应 \(W_i\) 除以 \(A^{i-2}\)。等式 (2)–(4) 均保持。于是可取 \(A=1\)，
\[
 B^2-6B+2=0,\qquad C=1-2B,\quad E=2-5B,\quad
 K=E-B^2+CB,\quad S_0=K+E+BC\ne0 .
\]
使用 [verify-linear.py](verify-linear.py) 在 \(\mathbb Q[B]/(B^2-6B+2)\) 上直接计算，覆盖两个实根。只依赖 Python 标准库，可用 `python -B verify-linear.py` 复验。

* 若 \(Q=0\) 且 \(R\ne0\)，由 (4) 得 \(D=F=G=0\)，(3) 的 13、11 行再给 \(j=0,\ EK=0\)，矛盾。
* 若 \(Q=R=0\)，则 \(DF=0\)。对 \(D=0\) 或 \(F=0\)，先用 11、13、12 三行解其它三量。前者行列式非零，解不满足 14 行。后者系数行列式零而增广矩阵有三阶非零子式。
* 若 \(Q\ne0\)，则 \(RG\ne0\)。简写 \(S=S_0\)，有
\[
 D=GX_0/S,\quad F=GY_0/S,\quad Q=GR/S,\quad SR=2X_0Y_0 .
\]
记 \(x_0=BG+KC+E^2/2,\ y_0=G+KB+EC\)，故
\(Y_0=j+y_0,\ SX_0=S(j+x_0)+G(j+y_0)\)。
11 行乘 \(S^2\) 得 \(aj+b=0\)，其中
\[
 a=G(2S+G)+BS^2,\qquad b=GS(x_0+y_0)+G^2 y_0+S^2(CG+EK).
\]
两式关于 G 互素，欧几里得算法次数为 \(2,3,2,1,0\)。故 \(a\ne0\)。记
\[
 j_*=-b,\quad Y_*=j_*+a y_0,\quad X_*=S(j_*+a x_0)+GY_*,\quad
 R_*=G(X_*+BSY_*)+S^2(Cj_*+a(GE+K^2/2)).
\]
它们依次为 \(aj,aY_0,SaX_0,S^2 aR\)。由 \(SR=2X_0Y_0\) 和 13 行，两式
\[
 aR_*-2X_*Y_*,\qquad
 GR_*+SG(BX_*+SCY_*)+S^3(Ej_*+KGa)
\]
须同时为零。但其欧几里得算法次数为 \(5,4,3,2,1,0\)，矛盾。

## 5　退化时必须回到原旗

若 \(A=0\)，由 (2) 依次有 \(C=E=B=K=0\)，由 (3) 得 \(D=Q=G=0\)。此时 \(X_0=F,\ Y_0=j\)，所以 \(DY_0=F X_0\) 迫 \(F=0\)。归一保证 j 极限非零。

本段恢复**沿列**的记号。设 \(\bar d=\epsilon^2d,\ \bar f=\epsilon^3f,\ \bar g=\epsilon^5g\)，同次幂缩放 \(x,y,z\) 和前缀 \(a,b\)。原旗的六、五、三次槽按缺次 \(2,3,5\) 缩放，得 \(\bar D_0\)。因 \(Y_0\to j_{\rm lim}\ne0,\ R\to0,\ S_0\to0,\ X_0\to0\)，由 W 的精确读出
\[
 |\bar f|\to\infty,\qquad \bar g/\bar f\to0,\quad \bar d/\bar f\to0.
\]
将 \(\bar g=2\bar d\bar f-\bar x\bar f-\bar y\bar d+\bar z\) 除以 \(\bar f\)，得 \(\bar d\to0\)。在模掉低槽的原读出平面内消去十二次旗得
\[
                  P-(F/Y_0)W=(j-(F/Y_0)W_8)\bar D_0 \bmod \langle1,X,X^2,X^4\rangle .
\]
故 \(\bar D_0\to X^8\)，且其三低槽满足
\[
                (K,E,B)-j(\bar D_0)_{6,5,3}=O(|F|).
\]
沿列 \(F=Q\bar f\ne0\)。

再将[半差补充 §3](HALF-DIFFERENCE.md) 的三槽向量式按上述缺次缩放。置 \(\bar M_i=\epsilon^{16-i}M_i\)，由带横杠的量照原式组成 \(\bar H,\bar D',\bar\Delta\)，则
\[
 (K,E,B)-j(\bar D_0)_{6,5,3}=Q\bar H+(\bar V-j)\bar\Delta,\qquad
                  \bar V=(N_8-q\nu)/(H\epsilon^7).
\]
这里 \(N_8\) 为原半差的八次系数。因 \(\bar a\to0,\ \bar b\sim-\bar f,\ \bar M_{12}-\bar a\bar d\to0\)，有
\[
 \bar H_6\sim\bar f^2,\qquad
 \bar H_5=\bar M_9-\bar a\bar g-\bar f(\bar M_{12}-\bar a\bar d)=o(|\bar f|),
 \qquad\bar\Delta_5\sim-2\bar f,\quad\bar\Delta_6=O(1).
\]
第五槽给 \(\bar V-j=O(|F/\bar f|)\)。第六槽则须 \(Q\bar H_6=O(|F|)\)，与 \(Q\bar H_6\sim F\bar f\) 矛盾。至此 (1) 必满秩。
