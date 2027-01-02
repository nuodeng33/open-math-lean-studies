# 从两份范数配对到有限环中的首一单位表。Lean 接口与边界

本批核 [484](./484-paired-module.md) 末段和 [485](./485-finite-return.md) 的代数施工。入口为 [GateMain](./GateMain.lean) 的 KSReturn.return_all。

## 一　输入

在 485 的手证中以 $R_0$ 表原正则环，本页对应 Lean 变量 $R$ 的实际环为
$$
               R=\mathcal T=R_0[u]/P[u],\qquad
                    q:R\to S=R/(a-XYu),\qquad f:R\to K=\mathbf C.
$$
$f$ 取唯一闭点。Lean 只假设 $R,S$ 为交换环，$K$ 为域，$f,q$ 均为单位环同态，并用以下条件。

* 在 $R$ 中，$f(x)\ne0$ 蕴含 $x$ 为单位。$f(u)=f(X)=0$，$f(\Phi)=1$。Lean 以 $F$ 表示 $\Phi$。
* $q(a)=q(XY)q(u)$，且 $q(x)=0$ 时 $a-XYu$ 整除 $x$。在 $S$ 中 $q(XY)$ 为非零因子。
* 令 $m=n+1\ge1$。按 [GatePoly](./GatePoly.lean) 的 Co 递归给出 $P,Q$ 的 $m+1$ 个系数，$Q'$ 的 $m$ 个系数。front 是 $(XY)^k$ 项的系数，form 是 $a,XY$ 的 $k$ 次齐次式，eval 是 485 的方括号，前者记号中 $k$ 为相应次数。$P'$ 只用其环元素。
* 取等式 $PP'=Q^2-\Phi\Delta (Q')^2$ 与 $P[u]=0$。以 $c,d$ 记 $Q,Q'$ 的 front 在 $K$ 中的像。要求 $c+d=0,\ c-d=\epsilon 2^t$，其中 $\epsilon,2$ 在 $K$ 中非零。这正取自 484 末节在 $a=0,\rho=\pm XY$ 的两次求值，$t=l+e_0$。

补充第二项的非零因子检验。485 在 $R_0[u]/(a-XYu)$ 中先消去 $(XY)^{2m}$，随后再模 $P[u]$。本入口还允许先模 $P[u]$ 再消去。因为 $\mathcal T$ 在 $R_0$ 上有限自由，$X,a-XYu$ 在其中为正则列，确实第二项模 $X$ 是 $a$。故在此 Noether 局部环交换正则列次序得到 $X$ 在 $S$ 中为非零因子。同理适用于 $Y$。

## 二　产出与核验

[GateNorm](./GateNorm.lean) 及 [GateRoot](./GateRoot.lean) 给一枚 $z\in R$，其剩余为一，且在 $S$ 内
$$
                  q(z)^2=q\big(\Phi(1+Xu)(1-Yu)\big).
$$
根按 $-Q[u]/Q'[u]$ 定号。令
$$
 T=1+(X-a-Y)u,\qquad M=1+Xu .
$$
在 $S$ 中 $T$ 与 $(1+Xu)(1-Yu)$ 的像相同，故可取 $D$ 使 $z^2=\Phi T+(a-XYu)D$。置 $E=\Phi T,\ G=E+XTD$。
[GateFinish](./GateFinish.lean) 用
$$
      (r_1,r_2,r_3,r_4;s)=(Tz^2,ME,G,MG;zEMG)
$$
实际构造 UnitTable。它等价于 485 的二次改对后整体缩放。四项满足 $Xr_1+(a-X)r_2+(-a-Y)r_3+Yr_4=0$，且 $s^2=\Phi\prod r_i$，五个剩余值全为一。整个推导适用于可能含幂零的商。

六份模块含 [GateAudit](./GateAudit.lean)，配套 [路径检查](./GATE-PATHS.txt)、[重编脚本](./gate-replay.py) 与 [日志](./GATE-VERIFIED.txt)。记录 SHA-256 为 72812EA9BB13280371CD5443AB1822B16FF7468A12966202E33E60B09A160773。Lean 4.37.1 单线程、零信任、警告作错，隔离源码重编、公理检查十九条、从入口到其它定理的十一条真实证明路径、逐模块与全新内核回放均通过。

本批仍依赖手证构造除子、标架、两份赋值及其最低项，手证首一式给有限自由局部环、上述正则列和任取泛根时的整次数。几何切锥与 K3 体积的取回也仅由手证给出。未将这些输入或一般霍奇猜想视为已形式化。
