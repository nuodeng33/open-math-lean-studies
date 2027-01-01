# 383　先在每一批候选中取一次范数，可不问这一次的次数是否偶数

沿 [382](./382-marked-loops.md) 第三节，给其中一枚 $D_i\to B$ 加上中间覆盖
$$
                      D_i\xrightarrow{c}Y\xrightarrow{p}B,\qquad
                    \deg c=e,\quad\deg p=k .
$$
均为连通光滑射影曲线的非常值态射。取 $k$ 奇。不限制 $e$。设原乘积在所述任一有序连通分量上为平方。若
$$
            \operatorname{Nm}_{D_i/Y}F_i
                     \sim F_*\,p^*G
$$
其中 $F_*$ 在 $Y$ 上，$G$ 在 $B$ 上，符号 $\sim$ 指有理函数差一非零平方，则
$$
            \operatorname{Nm}_{Y/B}F_*\sim1
                   \quad\Longrightarrow\quad F_*\sim1 .                \tag{1}
$$

## 一　先让和子格上的字符乘一次次数

扩大 $S$ 包含全部分歧及所用函数零极的像。对 $Y^\circ$ 上任一闭路 $\gamma$，将其全部 $e$ 条提升加在一起，末端按一份置换接上，给 $D_i^\circ$ 上一份整一圈。它经 $p_i=p c$ 的像在整同调中就是 $e[p\gamma]$，其中 $[p\gamma]$ 指填回穿孔后在 $H_1(B,\mathbf Z)$ 中取值。范数的开根单值，正是 $F_i$ 的开根字符作用在这份转移环上，因为所有函数值相乘时只会叠加各自的绕数。由 382，这给出
$$
        \ell_{\operatorname{Nm}_{D_i/Y}F_i}(\gamma)=\ell(e[p\gamma]).
$$

写 $\Lambda_*=p_*H_1(Y,\mathbf Z)$，$L=H_1(B,\mathbf Z)$。则 $e\Lambda_*\subset\Lambda$，而 $kL\subset\Lambda_*$，后者同样以有限覆盖转移环计算。因此
$$
                          \ell'(a)=\ell(e k a),\qquad a\in L
$$
在整格上有定义。其在 $\Lambda_*$ 上恰给 $\ell(ea)$，因为 $k$ 奇。这里不能在 $\ell$ 内先把 $e$ 拿到外面，$a$ 本身未必落在 $\Lambda$。

## 二　剩下一次奇数度便可读回

于是 $F_*$ 的开根字符沿 $Y^\circ$ 来自 $B^\circ$ 上的字符 $\ell'-\ell_G$，$G$ 在穿孔处可能有奇阶零极，故此处不先填回。按同一转移，$\operatorname{Nm}_{Y/B}F_*$ 的字符正好为该字符的 $k$ 倍。若是零，因 $k$ 奇，原底字符就为零。故 $F_*$ 在 $Y^\circ$ 上也有平凡的开根单值，从而在函数域为平方。

这页所用的奇性只属较低一层的中间盖。即使上方再有高偶次盖，也无法把一枚非平凡而范数平凡的中间字符解释为 382 中全局共同读数的来源。
