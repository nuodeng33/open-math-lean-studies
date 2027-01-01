# 任一首个非零阶都由约化参数和整类实现

**工作手证，待独审。** 仍取 [silent-I](./silent-I.zh.md) 的有限树构造，但令
$$
                   d=2a-3,\qquad a\ge2 .
$$
则 $H^1(\mathcal O_T)$ 中的 $\eta$ 提升到 $\widehat{\rm dR}/F^a$，却不能提升到 $\widehat{\rm dR}/F^{a+1}$。相应地，在 [silent-IV](./silent-IV.zh.md) 的任一非零允许方向 $b\in V^p$ 上，所得整类的负循环陈特征满足
$$
 \operatorname{ch}^-_{p+1}(x)
     \begin{cases}
         =0 &\text{于 }H^{2p+2}(F^{p+1}D/F^{p+a}),\\
         \ne0 &\text{于 }H^{2p+2}(F^{p+1}D/F^{p+a+1}).
     \end{cases}                                                     \tag{1}
$$
不要求把对应的巨大空间实际展开。首个非零阶对任何给定的 $p$ 都无上界。反方向已经由 [silent-V](./silent-V.zh.md) 给出，因为 $2(a+1)-3>d$。以下证明改进后的充分性。

## 一　固定总权的双支比较

沿 silent-II、III 的坐标与半自由分辨。令 $P'=P[x]$，先取绝对形式复形 $(\Omega^j_{P'/\mathbb C},\delta)$，只用内部微分，不作 de Rham 总化。两份分支环为
$$
           A_y=k[x,y],\qquad A_z=k[x,z] .
$$

对 $y,z$ 及其微分各计一，$x$ 计零、$dx$ 计一。对 $P$ 的自由生成元 $U$ 与 $dU$ 计同一个原始多项式总次数，即 silent-III 第一节的双次之和。$\delta$ 保持该总权。比较两支限制
$$
       \Omega^j_{P'/k}\longrightarrow
                       \Omega^j_{A_y/k}\oplus\Omega^j_{A_z/k}.
$$
当只留权 $\ge M$、$M>j$ 的部分时，在链上满射。因为右侧每项系数总有一个正次的 $y$ 或 $z$，可分别在相应颜色内原样提升，另支上为零。

断言上述绝对限制的**核**在内次 $-r$（$r\ge0$）的同调只可能在权 $\le j+r+1$ 内。先不加 $x$。用特征零导出 HKR，$H^{-r}(\Omega^j_{P/k},\delta)$ 正是 $HH_{j+r}(A_0/k)$ 的第 $j$ 份自然直和项，权分解与对两支限制相容。由 [silent-VI](./silent-VI.zh.md) 式 (1)，在 $j+r+1$ 以上此映射单射。目标只在内度零有同调，故核复形所需次数同调为零。加入 $x$ 时按所用 $dx$ 的个数 $v$ 分解，所加权恰为 $v$ 且形式数也增加 $v$，故同一上界成立。本断言只在 $M>j$ 时应用。

## 二　杀掉相对底的微分，不损失高权

仍令 $S=k[\alpha]$。在 $P'$ 的绝对微分中，把 $dz_j$ 换为 $d\alpha_j$，保留 $dy,dx,dU$。在两个分支的绝对微分中，分别将 $dy$ 或 $dz$ 换成 $d\alpha$，保留 $dx$。约定 $d\alpha$ 计一。全部换基与逆换基都不降低总权下界，因为 $\alpha$ 与 $y+z$ 的换元是以 $x$ 为附加坐标的三角多项式换元，所有微分系数仅在 $x,y,z$ 中取多项式。这里没有把 $\alpha$ 当作齐次变量。

相对形式取 $d\alpha=0$。在内复形中，$\Omega^j_{P'/S}$ 可用下列有界列消解
$$
 \cdots\longrightarrow
   \operatorname{Sym}^i E\otimes_k\Omega^{j-i}_{P'/k}
   \longrightarrow
   \operatorname{Sym}^{i-1} E\otimes_k\Omega^{j-i+1}_{P'/k}
   \longrightarrow\cdots\longrightarrow
     \Omega^j_{P'/k} ,
                                                                    \tag{2}
$$
其中 $E$ 是形式基符号 $d\alpha_j$ 的 $k$ 线性张成，$i=j,\ldots,0$，第 $i$ 列置于额外次数 $-i$。横向微分把一个对称位置移到外幂位置。沿两支也用同一列。

所有项只取总权 $\ge M$ 的子复形，$M>j$。在上述新基中，消解的正合性就是普通对称幂与外幂的 Koszul 列。具体把形式中的一枚 $d\alpha$ 换回对称位置，再按对称和外幂中 $d\alpha$ 的总个数除，给出所有正总个数档的收缩，且保持高权。系数微分 $\delta$ 与横向映射相容，因为 $\delta\alpha=0$。于是两边的总复形仍分别拟同构于相对高权子复形。两边各列的双支限制均满射，由第一节用 $M-i>j-i$。相对形式的双支限制亦满射，可在只余 $dx$ 的两支上直接提起有正次颜色系数的项。故在比较映射的核上，(2) 的总复形仍计算相对核。

令 $M=2a-2$，$2\le j<a$。考察相对限制核的内次 $2-j$ 同调。先取纵向 $\delta$ 同调。在第 $i$ 列，所需的绝对内次为 $2-j+i$，若为正则该项不存在。否则由第一节，计入对称位置的 $i$ 后可能出现的总权至多
$$
               i+(j-i)+(j-i-2)+1=2j-i-1<2a-2=M.
$$
故每一列均为零。有限列的谱序列给出
$$
 H^{2-j}\!\left(\ker[
 (\Omega^j_{P'/S})_{\ge M}\to
 (\Omega^j_{A_y/S})_{\ge M}\oplus(\Omega^j_{A_z/S})_{\ge M}],
                                                  \delta\right)=0 . \tag{3}
$$
得到的是整份高权子复形上消失，不仅仅是在某一份伴随分次上。

## 三　低阶校正只需全取一种颜色

保留 silent-II 的独立参数 $\alpha_j$ 和三角换元。本页的总权证明甚至不需要该页的多数选择，可将首项简化为
$$
             \beta_1=\sum_\ell\left(\prod_{e\in P_\ell}y_e\right) dx_\ell.
$$
它在 $y=0$ 一支为零，在 $z=0$ 一支等于 $dF$，总权为 $d+1=2a-2$。外微分在绝对高权子复形上不降界，传至相对形式同样如此。因此 $d\beta_1$ 在两支均为零且权至少 $M$。逐级用 (3) 在同一双支限制的核内取
$$
                    \delta\beta_j=-d\beta_{j-1},\quad 2\le j<a .
$$
右端内闭由前一步和两微分反交换得到。校正项依然在高权核内。合起来就是相对的模 $F^a$ 总次一闭链，沿两支严格为 $0,dF$，零形式项为零。按 silent-III 第三节专门化到实际约化环 $R$ 并粘合，即得所需提升。当 $a=2$ 时不需任何校正。

此处的通用参数不可直接删掉。若先施加 $\alpha=0$ 再取两支，所用普通 Hochschild 同调就不再是第六页的坐标轴交。这里不依赖那一步成为平坦换底。由 silent-V 的反向积分与 silent-IV 的乘法，(1) 得证。


对任意 $d\ge1$，实际有更统一的说法。树的同一首项按上述总权为 $d+1$，因此只要 $d\ge2a-3$，都可作模 $F^a$ 的提升。另一方向由 silent-V 必要。故该树第一次被检出的截断上标恰为
$$
                       1+\left\lfloor\frac{d+3}{2}\right\rfloor .
$$
