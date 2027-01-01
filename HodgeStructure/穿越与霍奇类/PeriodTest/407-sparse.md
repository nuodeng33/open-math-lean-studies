# 407　光滑曲线和纤维的小次数外积与一个稀疏性结论

沿 [406](./406-hodge-normalizer.md)，允许曲线亏格任意。取光滑射影曲线的和映射
$$
                  \sum_{i=1}^b h_i:\prod_i C_i\to E
$$
及一枚光滑连通纤维分量 $Z$。本页先设各 $h_i$ 非常值且在整一次同调上满，$b\ge5$。记
$$
        U_i=H^{1,0}(C_i),\quad
        A=\bigotimes_i(\mathbf C\oplus U_i),\qquad
                  a=(h_i^*\omega)_i\in A^1 ,
$$
乘法带通常交换号且同槽两个一次积为零。$\omega$ 是 $E$ 的非零全纯一次式。

## 一　到二次及三次乘积所需的精确性

这里的纤维连通。事实上和映射的临界集至多有限，因而 Stein 分解中的有限曲线覆盖未分歧，否则一枚分歧点上方整个正维纤维都临界。又任一位置已经在整一次同调上满，故未分歧中间层平凡。

对 $k=1,2$，一切 $Z$ 上全纯 $k$ 形式都由 $A^k$ 限制而来。确实如 [403 第四节](./403-no-dominance.md)，全部剩余槽的卷积反常，故在整纤维达到这里的对偶同调时不贡献，因为 $k<\dim Z-1$。只需来自将一枚 $C_i$ 换成 $E$ 的模型，即遗忘该槽到其余曲线积的拉回；取全纯部分仍满。这里已经不用 403 的亏格限制。

对 $k=1,2,3$，若 $\alpha\in A^k$ 在 $Z$ 上为零，则 $a\alpha=0$。事实上以 $\alpha$ 与共轭和积上的 Kähler 类 $H$ 测试纤维，得
$$
       0=\int_Z\alpha\bar\alpha H^{b-1-k}
               =c\int_{\prod C_i}(a\alpha)\overline{(a\alpha)}
                                                   H^{b-1-k}
$$
其中 $c\ne0$ 为归一常数，因该纤维的对偶即 $a\bar a$ 的非零倍数。全纯形式正定性给出所需等式。

对任一 $w=(w_i)\in A^1$，复形 $(A,w\cdot)$ 是各两项复形
$$
                      \mathbf C\xrightarrow{1\mapsto w_i}U_i
$$
的张量积。因而在次数低于非零 $w_i$ 数量时全正合。特别前述 $a\alpha=0$ 蕴含 $\alpha\in aA^{k-1}$。反向因 $a$ 在 $Z$ 上限制为零而成立。

## 二　用一个有限维特征值挑出稀疏位置

给 $u\in A^1$，置 $\bar A=A/(a)$。若在二次
$$
                         H^2(\bar A,u\cdot)\ne0,
$$
则存在一枚 $\lambda\in\mathbf C$ 使
$$
                    \#\{i:u_i\ne\lambda a_i\}\le2 .                    \tag{1}
$$
确实，给代表 $\alpha$ 写 $u\alpha=a\beta$。则 $a u\beta=0$，第一节的正合性使 $u\beta$ 为 $a$ 倍，故 $\beta$ 仍给一枚二次类。它的选择相差 $a$ 倍，改原代表 $\alpha$ 加上 $u\gamma+a\delta$ 则可将 $\beta$ 改成 $\beta-u\delta$。于是 $[\alpha]\mapsto[\beta]$ 是有限维线性自映射。

取特征值 $\lambda$ 和非零特征向量，写
$$
         \beta=\lambda\alpha+u\gamma+a\delta,\qquad
                     (u-\lambda a)(\alpha+a\gamma)=0.
$$
若 $u-\lambda a$ 有至少三枚非零位置，则第一节给 $\alpha+a\gamma=(u-\lambda a)\eta$，与所取非零类矛盾。

若再外乘若干未参与和等式的固定曲线，$A$ 也加上相应的因子，$a_i$ 在这些位置为零。上述两节仍成立。第一节的满射改用 Künneth，正定性也可在整积上用新的维数；$a$ 的非零位置数仍至少五。
