# 把正负一次的幂等换成一个常模上的稳定幂等

取 [233](./233-band-one.md) 的幂等，改写成
$$
              e(T)=a/T+b+cT,\qquad a,b,c\in M_d(R).
$$
故 $a^2=c^2=0,\ ab+ba=a,\ bc+cb=c,\ b^2+ac+ca=b$。令 $M=aR^d$。$b$ 保持 $M$，且 $b^2-b$ 在 $M$ 上为 $-ac$，经过自由模 $R^d$。故
$$
               \bar b=b|_M\ \in\operatorname{End}_{D_{\rm sg}(R)}(M)
$$
是一个幂等。此处 $D_{\rm sg}$ 是有界有限生成导出范畴模完美复形，**未取幂等完备化**。

**手证结论。** 如果 $\bar b$ 在此三角范畴内已有分裂，则 $\operatorname{im}e(T)$ 的约化类为零，连整数倍也不用取。换成 $cR^d$ 同样成立。特别，两端系数像只要有一个具有有限投射维数，就已经足够。

## 一　一个格与一份正合列

置 $B=R[T],\ Q=B^d$。在 Laurent 自由模内取
$$
      U=eQ\oplus(1-e)Q=Q+T^{-1}M,\qquad
               0\longrightarrow Q\longrightarrow U
                     \xrightarrow{\ \pi\ }i_*M\longrightarrow0,        \tag{1}
$$
$i$ 为 $T=0$ 的闭浸入，$\pi$ 读出 $T^{-1}$ 项。等号因 $Q$ 在左边，$e$ 作用于常向量得到所有负一次首项，且两像只交于零。$U$ 有限生成，$T$ 在其上单射，$e$ 保持 $U$。

在 $D_{\rm sg}(B)$，$\pi$ 为同构，记 $p=\pi e\pi^{-1}$。不能在普通模上把 $p$ 直接读成 $b$，因为 $e$ 一般不保持 $Q$。下面把这份误差记清。

## 二　余下误差构成平方零理想

$\mathbf L i^*$ 和 $i_*$ 都保持完美复形与有界相干复形，故伴随也下降至两侧的奇性范畴。标准的二项消解给
$$
             \mathbf L i^*i_*M=M\oplus M[1].
$$
此分解对 $M$ 自然，可把 $\mathbb C[T]$ 上零点的 Koszul 消解与 $M$ 在 $\mathbb C$ 上张量得到，余单位为投影至 $M$。因此有加法分解
$$
 \operatorname{End}_{D_{\rm sg}(B)}(i_*M)
  =\operatorname{End}_{D_{\rm sg}(R)}(M)
      \oplus \operatorname{Hom}_{D_{\rm sg}(R)}(M[1],M).
$$
第一项用 $i_*$ 作环截面，第二项构成平方零理想。具体地，取 $\epsilon_M:i_*M\to i_*M[1]$ 为
$$
 0\to i_*M\xrightarrow{\,T\,}M[T]/T^2\to i_*M\to0
$$
的连接箭头。这里中项函子也保持完美复形。
$\epsilon_M$ 在伴随下是从 $M\oplus M[1]$ 投到 $M[1]$，至多相差通用负号。可先在 $\mathbb C[T]$ 的长度一消解计算，再与 $M$ 张量。于是第二项每份箭头是 $i_*f\circ\epsilon_M$。$\epsilon$ 对导出箭头自然且连续两次为零，后者也由 $\mathbb C[T]$ 上零点没有二次自扩张直接得到。故上述理想平方零。

现在 $\mathbf L i^*U=U/TU=M\oplus(R^d/M)$，先读负一次再读常项。$\mathbf L i^*\pi$ 在第一份 $M$ 上正是自然包含 $M\to M\oplus M[1]$。确实 $m\mapsto T^{-1}m$ 由 $M[T]\to U$ 给出，其与 $\pi$ 的复合是模 $T$，导出拉回后就是所称包含。$\mathbf L i^*e$ 的左上块为 $b|_M$，因为 $aM=0$。故 $p$ 在上一环分解的第一项恰为 $\bar b$。两枚幂等 $p$ 和 $q=i_*\bar b$ 模平方零理想相同，乘 $pq+(1-p)(1-q)$ 即给可逆的交织箭头。

## 三　从分裂回到真正的投射模

若 $\bar b$ 在 $D_{\rm sg}(R)$ 内分裂为物件 $N$，则 $eQ$ 在 $D_{\rm sg}(B)$ 内同构于 $i_*N$。将这个同构在有界相干导出范畴中写成屋顶
$$
                        eQ\longleftarrow D\longrightarrow i_*N .
$$
两箭头的锥均完美，因为商掉的子范畴厚，右箭头也在商中可逆。现在局部化到 $T$ 可逆处，右端消失，故中间的 $D$ 局部化后也是完美复形。由两个三角形在 **完美复形的** $K_0$ 内求差，得到 $\operatorname{im} e(T)$ 的类是两份原 $B$ 上完美锥的类之差的限制。这里只在有界相干群 $G_0$ 中求差不足以成立。按 231，$K_0(B)$ 只有秩，故结论成立。对 $c$ 换 $T$ 为 $T^{-1}$ 即可。

最后，$M$ 具有有限投射维数时它在奇性范畴内已经为零。此时也可直接看 (1) 中的 $i_*M$ 完美，所以 $U$ 的两个直和项都完美。尚未证明一般的 $\bar b$ 在未完备化的范畴内分裂。
