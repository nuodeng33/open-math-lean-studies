# 两枚非实特征的局部变化强迫整个辛群

若 $\lambda\ne\pm 1$，在 [371](./371-fixed-prym.md) 的 $124$ 维层上，参数单值 Zariski 闭包的连通分支是 $\mathrm{Sp}_{124}$。理由如下。几何单值保持 [370](./370-reflected-roots.md) 的非退化反对称型 $Q(\alpha,R_1^*\beta)$，统一符号扭也保型。由 372、373，连通分支不可约，且整群含一枚半单算子，在两枚轴上给 $\lambda,\lambda^{-1}$，余下恒等。下面直接给出所需李代数论证，包含 $\lambda$ 阶数三和四时的指数重合。

## 一　要得到的一枚无穷小算子

将辛空间写成
$$
           E=\mathbb C e\oplus Z\oplus\mathbb C f,
               \quad (e,f)=1,\qquad Z=\langle e,f\rangle^\perp .
$$
记 $H$ 为三块上的 $1,0,-1$，按 $\operatorname{ad}H$ 将 $\mathfrak{sp}(E)$ 分为 $-2,-1,0,1,2$ 五档。$S=(\lambda,I,\lambda^{-1})$ 的共轭在第 $j$ 档上乘 $\lambda^j$。令 $\mathfrak h$ 为连通分支的李代数，半单、不可约且受 $\operatorname{Ad} S$ 保持。若 $H$ 规范化 $\mathfrak h$，就已有 $H\in\mathfrak h$。确实半单李代数上的导子为内，或直接用迹型把 $H$ 分解为 $\mathfrak h$ 的投影及其正交项。迹型在 $\mathfrak h$ 上非退化，取紧实形即知。
其正交项与 $\mathfrak h$ 的括号既在 $\mathfrak h$ 内，又在正交补内，故由不可约性，该项为标量。辛李代数中标量只能是零。

一旦有 $H$，即有微分为 $H$ 的一参数群，由 [363](./363-two-weights.md) 知 $\mathfrak h=\mathfrak{sp}(E)$，因为另两种标准模不保辛型。同样若有任一非零半单元素，只有相反的两个一重非零特征值，归一化后也可用同一论证。$\lambda$ 阶数至少五时，五档特征值不同，所以 $\mathfrak h$ 自动按五档分解，$H$ 规范化它，至此已成。

## 二　三阶和四阶的重合档

用 $uv$ 表 $\operatorname{Sym}^2 E$ 内的乘积，即辛算子
$$
               w\longmapsto (u,w)v+(v,w)u .
$$
若 $\mathfrak h$ 与仅作用在 $\langle e,f\rangle$ 上的 $\mathfrak{sl}_2$ 有非零交，则这份交受 $\operatorname{Ad} S$ 保持。有 $H$ 项时可投出 $H$。否则若有两份 $e^2,f^2$ 的非零系数同时出现，该算子在二平面上半单可逆，已有所需元素。若含单独的 $e^2$ 或 $f^2$，按下一段亦可结束。

确实若有 $u^2\in\mathfrak h$、$u\ne0$，则连通分支作用下 $u$ 的轨道不可约且张满 $E$，所有轨道向量的平方都在 $\mathfrak h$ 中。固定其中一枚 $v$，一般轨道向量 $w$ 与之配对非零，于是两平方的括号给出 $vw$。按稠密性及线性便有 $vE$，再让 $v$ 变动得到整个辛李代数。

故可假设与该二平面李代数的交为零。若阶数四，仅两份最高绝对值档合并，分量全在该二平面李代数内，故投到此档为零。剩下各档分开，仍得 $H$，矛盾。

## 三　三阶不可能只靠混合项

阶数三时，负一次和正二次合并，正一次和负二次合并。由于没有孤立的二次档，$\mathfrak h$ 的两份非平凡特征部分是图
$$
               fu+\alpha(u)e^2\quad(u\in U),
           \qquad ew+\beta(w)f^2\quad(w\in W),
                         \qquad U,W\subset Z .
$$
零档保持 $U,W$，因为零档为 $\mathbb C H\oplus\mathfrak{sp}(Z)$ 的子空间。故 $\langle e,f\rangle+U+W$ 为子模，不可约性迫使 $U+W=Z$。

将第一图中 $u,v$ 的两枚元素取括号，得到
$$
            (u,v)f^2+2e\big(\alpha(u)v-\alpha(v)u\big).
$$
它在第二张图内，故 $\alpha(u)v-\alpha(v)u\in W$，并且辛型在 $U$ 上的秩至多二，因为
$$
       (u,v)=2\beta\big(\alpha(u)v-\alpha(v)u\big)
$$
（此式右边可用 $\beta$ 到 $Z$ 的任一线性延拓）。同理在 $W$ 上秩至多二。若 $\alpha\ne0$，有 $\ker\alpha\subset W$，从 $U+W=Z$ 得 $W$ 在 $Z$ 中余维至多一。这使辛型在 $W$ 上的秩至少 $\dim Z-2=120$，矛盾。同理 $\beta=0$。于是又回到五档分解，得证。

此处只出现一次三阶或四阶权的相撞，不要求将参数再开根展平。
