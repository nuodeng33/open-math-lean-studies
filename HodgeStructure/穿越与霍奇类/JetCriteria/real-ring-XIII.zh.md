# 一条实圈（十三）在全谱支撑上可见实圈读数，奇异集上却一个方向也留不下

回到 [第九份](./real-ring-IX.zh.md)–[第十一份](./real-ring-XI.zh.md) 构造的 $Z=Z_0\times E$，$S=Y(\mathbf C)\times C$。在全底射影紧化取 $F=L\otimes J^b$、$D=D_1$。因 $b$ 足够大，$F$ 丰沛，且第十份的矩阵在全部秩层横截。写
\[
          \mathcal K(W)=\ker\bigl(H^*(Z,\mathbf Q)\to H^*(Z-W,\mathbf Q)\bigr)
\]
为闭集 $W$ 上全部带支撑类的普通像。$j:S\to Z$ 表示实点映射，$\operatorname{ch}(a)=c\beta$ 为该处合用的实际虚类。

**结论。** 在所有次数上有
\[
 \begin{split}
       j^*\mathcal K(D)&=(j^*\beta)\ j^*H^*(Z,\mathbf Q),\\
       j^*\mathcal K(\operatorname{Sing}D)&=0 .                          \tag{1}
 \end{split}
\]
因此若 $j^*\beta=w\boxtimes\eta_C\ne0$，则在第 $2r$ 次，支撑在完整 $D$ 的类在 $S$ 上的像恰为这一条直线。它由[第十份式 (2)](./real-ring-X.zh.md) 的实际除子幂取到。把支撑压到整个余维三奇异集时连这条线都消失。此处连支持类本身的霍奇型都不要求。

事实上 $F|_S$ 的正次陈特征恰为 $c\,j^*\beta$，故正次陈类理想的限制由这一项生成。此项平方为零，因为 $\eta_C^2=0$。而 $\operatorname{Sing}D=D_2$，代入 [第十二份](./real-ring-XII.zh.md) 的等式及平方理想范围，即得 (1)。

在不作纯次数准备时仍有以下结论。设 $Z=Y\times\bar Y\times E$、$F$ 为任意秩 $l$ 丰沛丛，取得横截各秩层的方阵如第十二份。则
\[
 \begin{split}
    \mathcal R\,j^* \mathcal K(D_1)^{2r}
           &=\mathbf Q\cdot\mathcal R\,j^* c_r(F),\\
    \mathcal R\,j^* \mathcal K(D_i)^{2r}
           &=0\qquad (i\ge2).                                          \tag{2}
 \end{split}
\]
这里 $\mathcal R=\pi\int_C$ 与 W1593 同。因为每份 $c_a(F)$ 的次数是正偶，若在总次 $2r$ 中再乘另一正偶次，沿实圈积分后两者在 $Y$ 上都还正次，由 $\pi$ 消去。唯一余项为 $c_r(F)$ 自身。特别 (2) 处的可能非零方向始终有实际代数来源。

## 几张可同时检验

对任意有限多份闭集 $W_\nu$ 都有
\[
                  \mathcal K\left(\bigcup_\nu W_\nu\right)
                                  =\sum_\nu\mathcal K(W_\nu).
\]
只要从各自的光滑射影解消取不交并到这张并集的适当满射，沿用第十二份式 (2) 的最高权论证即可，不要求各张之间横截。

因此对任意 $b$ 维子空间 $P_0\subset P$，考察用几张所讨论的横截行列式除子作共同支撑，让带支撑上同调经 $\mathcal R\,j^*$ 后包含 $P_0$。有下列精确结论。

* 若 $P_0\not\subset\epsilon(B)$，则任意有限批也做不到。
* 若 $P_0\subset\epsilon(B)$，最少张数恰为 $b$。允许全部支撑类都只取有理上同调时这一数仍然不变。

下界由 (2)，上界取一组基的实际循环分别用第九、十份即可。每张都可要求有限平坦谱盖、全部对称单值、只有一个额外的 Weil 除子方向、以及同一谱盖在实圈上每处至多一枚正向单根。不同谱盖之间没有联立的单根限制。

故在已证明的适用范围，满足精确谱条件的支撑一旦用普通上同调达标，即在相同支撑中有实际循环达标。未知处是能否直接由任一允许类迫使这一族**特定**支撑中的一份出现。
