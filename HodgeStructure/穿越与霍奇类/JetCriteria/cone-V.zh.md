# 锥面取值五　任意混合来源的首次有理霍奇缺口不增不减

沿[四](./cone-IV.zh.md)。设 $n$ 奇或满足第四份的偶维条件。所有 $d_i\ge3$，$X$ 很一般，$T$ 预先指定。记
$$
 \mathfrak D^a(M)=
 \operatorname{Hdg}^a(M)/\mathrm{cl}\,\mathrm{CH}^a(M)_{\mathbb Q}.
$$
它对乘上代数类为分次模。$Z=\prod_i Z_i$。若 $2a\le n$，则由 $f$ 的拉回有实际同构
$$
 \boxed{\quad
 \mathfrak D^a(T\times X)
  \simeq
 \mathfrak D^a(T\times Z)\ \big/\
     \sum_{i>1}(h_i/d_i-h_1/d_1)
                       \mathfrak D^{a-1}(T\times Z).\quad}             \tag{1}
$$
对 $a=0$ 右侧所除部分为零。特别在不超过 $n/2$ 的全部余维中，若 $T\times Z$ 有最小失败余维 $a$，则它在 $T\times X$ 上仍是最小者，且**整份有理缺口**不增不减。每个可能的 $a$ 都使用同一张 $X$。这里不假设任何原始投影已经代数。

## 一　证明

由第四份的一槽单值计算，全部 $T\times X$ 上有理霍奇类均从 $T\times A$ 拉回，且被完全单值逐点固定。反过来，[第二份第三节](./cone-II.zh.md)说明全部实际代数上同调类也从这里的实际代数类拉回。因 $g^*H=f_1^*h_1/d_1$，射影空间 $P$ 可以去掉。于是只须确定
$$
      (\mathrm{id},f)^*: H^{2a}(T\times Z)\to H^{2a}(T\times X)
$$
的核。

核恰为各份 $(h_i/d_i-h_1/d_1)H^{2a-2}(T\times Z)$ 之和。事实上按 $T$ 的次数及各 $Z_i$ 的原始次数分开。每项只余同一总幂次 $j$ 的超平面单项式。在当前次数范围，任意改分配都不触及任一原始串的末端，因为 $2j+\sum b_i\le n$ 蕴含 $j\le n-b_i$。将 $h_i/d_i$ 全部改为 $h_1/d_1$，差恰在所列各像之和内。余项的拉回按[三，式 (1)](./cone-III.zh.md)独立，故核恰如所述。由于乘超平面差为霍奇态射，核内的有理霍奇类可在源按半单性取有理霍奇原像。再模去真正的代数类即得 (1)。

## 二　多个任意维目标可在一张公共覆盖上同时检验

给任意有限批光滑射影目标 $B_i$ 及正整数 $p$。取
$$
          n>\max(2p,\dim B_1,\ldots,\dim B_t)
$$
为奇数，补成 $Z_i=B_i\times\mathbf P^{n-\dim B_i}$。射影丛公式说明到余维 $p$ 为止，$T\times\prod_i B_i$ 与 $T\times Z$ 的首次失败余维相同，首次失败处缺口同构。结合 (1) 即得
$$
  \begin{aligned}
  &\text{$T\times\prod_i B_i$ 至余维 $p$ 的全部有理霍奇类均代数}\\
  &\qquad\Longleftrightarrow\
  \text{$T\times X$ 至余维 $p$ 的全部有理霍奇类均代数}.
  \end{aligned}
$$

也可取偶维 $n=2p$，只要 $\dim B_i\le2p$，全部次数同为充分大的 $d$。这样将许多簇的张量问题放到同一张中维射影簇，覆盖的典范类仍可很丰沛。若事先选一张任意 $B^n$，并给任意多份副本作为不同位置，取 $p=\lfloor n/2\rfloor$，则所有指定副本的低余维命题也在同一张 $X$ 上等价。没有宣称由这些等价自动解决原来的问题。
