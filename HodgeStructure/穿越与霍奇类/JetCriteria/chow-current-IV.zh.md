# Chow 变换 IV　反演断言的适用边界

独立核查记录。I–III 中的证明均不取此处讨论的反演定理为前提。

## 一　可核查文字

[M. Méo, Chow forms and complete intersections in the projective space, Bull. Sci. Math. 197 (2024), 103505，公开摘要和引言](https://www.sciencedirect.com/science/article/abs/pii/S0007449724001234)
所指的是引言中标明见 §3.3 Theorem 1 的陈述。
其量词先给 \(X\) 上闭的双维数 \((p,p)\) 流 \(T\)，
\(p=\dim X-q\)，假设 \(\{T\}\in H^{2q}(X,\mathbf Q)\)，
再选 \(C_{q-1}(X)\) 的一个不可约代数分量 \(M\) 与线性表
\(L_M:H_{q,q}(X)\to H_{1,1}(M)\)，
使 \({}^{t}L_M\widehat{\mathcal C}_{|M}(\{T\})=\{T\}\)。
因此引言没有要求同一 \(M\) 和同一反演表适用于所有 \(T\)。
引言另述射影空间上对流的反演，二者逻辑上分开。
公开片段说明光滑输入沿关联双投影作变换。

本次仅核到上述 2024 文字，未见 §3.3 全文。
无法从预览确定奇异 \(M\) 上 \(H^{1,1}\) 的完整定义、
对关联支的赋重、上式的配对定义及具体反演论证。
未使用需验证的作者稿入口，未使用付费内容。

在 [Crossref 作品元数据](https://api.crossref.org/works/10.1016/j.bulsci.2024.103505)、
[该刊题名检索](https://api.crossref.org/works?filter=from-pub-date%3A2024-01-01%2Cissn%3A0007-4497&query.title=Corrigendum%20to%20Chow%20forms%20and%20complete%20intersections%20in%20the%20projective%20space)、
[OpenAlex 记录](https://api.openalex.org/works/W4401947108)
及 [HAL 著录](https://hal.science/hal-04864661v1)
的检查中未定位到勘误或撤稿。记录没有给出可靠的第二份公开全文。
检索无结果不能用来判断证明是否成立。

## 二　各定义对应的逻辑

对任意有理霍奇类取光滑闭 \((q,q)\) 代表即可。
若对非零类存在引言所说的线性反演，变换输入给转置的一项不能为零。
按下列几种解释，II 立即给与该类非零相交的 \(q\) 维代数循环。

* 按普通关联同调或规范带重关联在交上同调中的像解释，用 I (4)。
* 按解消后双投影的 \(H^2\) 解释，用 II (1)。
* 按光滑基变换相容的普通混合霍奇结构态射解释，用 I 的纯权二像。
* 按奇异底上取流再商去 \(d\) 边界、\(dd^c\) 边界或 \(\bar\partial\) 边界解释，
  若允许任意流作原函数，用 II (2) 后的推前等式。

即使反演算子无有理性或无霍奇相容性，以上推论只用它在零上取零。
若改在只准某些特殊势的商、某些正则化函数空间
或依赖具体代表的未取商流上反演，则需要分开查证。
故单凭该引言不能引用为已核的一般解。

[M. Méo, Chow transformation of coherent sheaves (2023), §1 和 §4](https://doi.org/10.1515/coma-2022-0147)
有 [公开文本](https://hal.science/hal-04131811v1)。
§1 提及其具体流反演算子不普遍与微分交换。
§4 另行从逼近入手。III 给出了对该文 §4.1 两步的检验。
这些是对 2023 论证的限制，不能推断 2024 的 §3.3 采用了同样论证。
