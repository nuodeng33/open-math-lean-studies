# 602　一次 Čech 降阶只增加一层极点

令 $X^n\subset\mathbf P^r$ 光滑射影，采用 [第 588 页](./588-pole-affine.zh.md) 的紧化 $Y=X\times\mathbf P^{r\vee}$、关联边界 $D$ 及迹一仿射丛 $U$。取充分高的嵌入。对任意 $t=a+b$ 及 $\alpha\in H^{a,b}(X)$，存在真正的闭全纯 $t$ 形式 $\beta$ 于 $U$，代表 $q^*\alpha$，且
$$
                  \beta\in H^0(Y,\Omega_Y^t(\log D)(bD)).                     \tag{1}
$$
特别对 $\rho<R$，有 $|\beta|_\Omega\le C R^b\|\alpha\|$。$\rho$ 为矩阵半径，$\Omega$ 为 [第 583 页](./583-pole-line.zh.md) 的缩放度量，换到与标准 Segre 相容的度量只改常数。$a,b$ 次序不能交换，分母层数由反全纯指标决定。

## 一　准备的消失

可保证
$$
            H^u(Y,\Omega_Y^j(iD))=0,\qquad i\ge1,\quad u>0,\quad j\ge0.       \tag{2}
$$
确实 $D$ 的线丛是两份外积。$X$ 侧由 Serre 消失，先一次取极化的充分高幂，所有正幂对有限多 $\Omega_X^j$ 同时够用。射影空间侧 $H^u(\mathbf P^r,\Omega^j(i))=0$ 在 $u>0,\ i>0$ 成立，由 Bott 公式，亦可按 Euler 列的各外幂和齐次 Koszul 正合序列。于是 Künneth 给 (2)，即使射影空间维数因取高嵌入而增大也无碍。

## 二　只用通常微分层的高次消失

在射影 $Y$ 上取一份有限仿射开覆盖。按代数 de Rham 比较及射影霍奇过滤，由于 $\alpha\in F^a$，投影拉回在 $Y$ 上可由 Čech–de Rham 总复形的一份闭链代表，形式次数至少 $a$，故 Čech 次数至多 $b$。也可直接用紧 Kähler 的 Dolbeault 过滤及 Stein 覆盖作解析版。允许下列两种操作：
$$
 \Omega_Y^j(\log D)((i-1)D)\ \subset\ \Omega_Y^j(iD),
       \qquad
    d\big(\Omega_Y^j(iD)\big)\ \subset\ \Omega_Y^{j+1}(\log D)(iD).
$$
两者均由光滑边界局部方程 $w$ 即见，后一项中对 $w^{-i}$ 求导只多出 $-i\,dw/w$。

现在从 $i=1$ 到 $i=b$。在第 $i$ 步，最高尚存 Čech 次数为 $b-i+1>0$，该项系数至多在左边的对数层，因总链闭而 Čech 闭。按包含和 (2)，找出右边普通微分层中的 Čech 原像。从总链中减去它的总边界，最高项消失，并在下一格只加上一份后一个包含所允许的形式。总微分号按 Čech 在前、形式微分带 $(-1)^{\mathrm{Čech\ degree}}$ 即可。始终在允许亚纯极点的总复形内做，故限制到 $U$ 后真是同一个类。

完成 $b$ 步，仅余 Čech 零次的闭全局形式 (1)。$b=0$ 直接取原全局形式。在各有限维型上逐基作此选择并线性延拓，得所述范数控制。没有对对数形式层本身作高次消失假设。
