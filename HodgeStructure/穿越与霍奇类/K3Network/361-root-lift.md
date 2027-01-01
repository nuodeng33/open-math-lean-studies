# 从删除微分逐次求原像，以及 RootLift 的核验范围

沿 [357](./357-delete-complex.md)–[359](./359-double-family.md)。这里把 358 末段换成一条直接算法，再核验 359 取回真实层的两侧模计算。两部分可用任意交换环。

## 一　每次只需多用两个位置

固定普通上同调中的一个非零次数。中间模 $M$，两侧为 $U,V$。记相邻两份删除微分为 $d:U\to M,\ e:M\to V$，插入微分为 $b,c$。若有
$$
                 dh+ke=1,\qquad(e+c)(d+b)=0 ,
$$
则任取 $(e+c)x=0$ 有
$$
         (d+b)hx=x+Nx,\qquad N=bh+kc,\qquad(e+c)Nx=0 .
$$
故对 $N^a x=0$ 的任一 $a$，可取原像 $\sum_{j=0}^{a-1}(-1)^j hN^j x$。

在 358 中，按每一种单对象分别看有限维重数空间，且按子词长度分次。删除微分降低长度一，357 在中间项给正合，故可取增长度一的 $h,k$。具体地在各长度选 $\ker e$ 的补，$k$ 在 $e$ 的像上取由此给出的逆，余下为零，$h$ 在 $\ker e$ 上取 $d$ 的任意分次逆像，补上为零。插入微分增加长度一，所以 $N$ 增二。若总词长 $l$，只需 $a=\lfloor l/2\rfloor+1$。这里并未在实际层范畴对任意正合列取分裂。

[KSRootLift.eliminate](./RootLiftTail.lean) 将任意带上述收缩的模与有限过滤作为输入，要求 $bh,kc$ 都把第 $i$ 层送入第 $i+2$ 层。它先用 [RootLiftScale](./RootLiftScale.lean) 的闭元递推，再从过滤末端逐步返回，给出所需正合性。其结论为原像存在，用的是上式逐步后代而不预设矩阵秩连续性。

## 二　从两侧得到中心

[KSRootLift.readback](./RootLiftRead.lean) 的变量依次是
$$
          U^{-1}\xrightarrow p M^0\xrightarrow i U^0
                       \xrightarrow q M^1\xrightarrow j U^1 .
$$
在两个 $M$ 位置都要插入一份自身乘 $s$，再令长列正合。另设 $\ker(ip)\subseteq\ker p$，且 $jq$ 的像包含 $j$ 的像。这两条分别由 358 在负一次及正一次的集中性得到。正侧还假设 $M^1$ 被某个 $s$ 的幂杀掉。此项在几何中是因为删去中心后原卷积为普通层，故局部有限生成的 $M^1$ 仅在中心有支撑。

读回结果包括 $M^0$ 的全部 $s$ 幂挠均被 $s$ 杀掉，故在 $sM^0$ 内乘 $s$ 单射。中心闭元恰为 $i$ 的像，且
$$
             i(x)-i(y)\in\operatorname{im}(ip)
              \quad\Longleftrightarrow\quad sx-sy\in s^2 M^0 .
$$
所以用 $sx$ 代表 $sM^0$ 的中心类时，$i(x)$ 的同调类正给出识别。证明由 [短段](./RootLiftBase.lean)、[负侧](./RootLiftLow.lean)、[正侧](./RootLiftHigh.lean)、[中心](./RootLiftFibre.lean) 组成。

## 三　实际验收

[重放入口](./rootlift-replay.py)、[公理表](./RootLiftAudit.lean)、[路径](./ROOTLIFT-PATHS.txt)、[整包记录](./ROOTLIFT-VERIFIED.txt)。Lean 4.37.1 单线程、信任级别零、警告按错误处理，八个模块重编。十六项定理的公理限于 propext、Classical.choice、Quot.sound，两个入口通向其余十四项的证明路径全部查得。局部逐模块与独立 leanchecker --fresh 均通过，九项哈希已读回比对。

本包不形式化 357 的导出计算、几何相对卷积、过滤分次来源、平坦性与原始行列式的几何非零性。这些属于所引各页的手证。
