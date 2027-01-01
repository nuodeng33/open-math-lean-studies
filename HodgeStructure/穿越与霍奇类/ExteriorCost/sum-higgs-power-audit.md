# 十一档和两份实际四维支配的 Lean 接口

[HiggsPower](./HiggsPower/) 处理 [238](./sum-higgs-eleven.md)–[244](./sum-higgs-forty-eight.md) 的以下算术、方程和切向。它不要求预先输入十一档的分类或三份切向独立。

## 一　一般分母及最小覆盖

[HpArc](./HiggsPower/HpArc.lean) 的 Visible 直接用两处逐项标号区间定义。给正的 $e,n$，$nd=12e$。[orbit](./HiggsPower/HpTable.lean) 证明，所有 $0\le j<d$、$(j,d)=1$ 都能看到 $nj$，当且仅当 $d$ 属于 238 的十一档。先由两处区间得到闭缺段，再比较两条整数不等式，使用 244 的全域证明。短区间只用内核可复算的有限判断。

[smallCover](./HiggsPower/HpModels.lean) 取 $e=5,6,7$ 的并集，恰好是整表。[single 与 noPair](./HiggsPower/HpMinimum.lean) 按需要的全部字符阶证明单个正次数 $e$ 恰需 $210\mid e$；若限制 $e\le7$，两份不够。

## 二　带号三次积

[HpBack](./HiggsPower/HpBack.lean) 给 240 的三式消元和两向恢复，保留 $X\ne0,\ d_r\ne0$；[HpRay](./HiggsPower/HpRay.lean) 自 $(1,1,1)$ 投直线，给出标量方程的另一根和斜率读回。[patch](./HiggsPower/HpPoint.lean) 在 $r=2,s=3$、方向 $(1,0,2)$ 读到全部所需分母非零并避开奇纤维。

## 三　无扭三次积

[HpQuartic](./HiggsPower/HpQuartic.lean) 的 seed、freshPoint 给 241 的四次式恒等和旋转不变初值。[HpCoeff](./HiggsPower/HpCoeff.lean) 给微小运动的一阶与余项、$D=(2\mathrm i/V)D_0$。令
$$
         \dot A=a+b u,\qquad
          -\mathrm i\dot D/V=c+d u+e u^2 .
$$
当 $\dot P=pu+qu^2+ru^3$，即为 [HpCompare](./HiggsPower/HpCompare.lean) 的 Tangent。由在 $0,\pm1,\pm2$ 的五个值算出全部系数方程，并有反向。[resolve](./HiggsPower/HpJet.lean) 消去余列得
$$
                  4r+2\mathrm i\sqrt2\,q-3p=(4+2\sqrt2)a .
$$
[localTest](./HiggsPower/HpReady.lean) 取得当 $\dot P=0$ 时初式两张系数全固定，故方阵微分可逆。把旋转 $\rho$ 的输入调成 $z=\rho^{-1}$ 后，取 $z=1,-1,\mathrm i$，对应 241 的旋转方向取反或换序。各给 $p z,q z^2,r z^3$。同文件的 readThree 证明三次 $a$ 都为零就迫 $p=q=r=0$。这是切向秩三的全核检验。

[HpSwitch](./HiggsPower/HpSwitch.lean) 另核 240 的二次扭和 243 的两份坐标变换。局部系统、几何分歧、代数支配、解消、实际循环和正特征计算均不在此包。
