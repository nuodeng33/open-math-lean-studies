# 秩一像、两端的带号和与三张例外的精确线性输入

[PencilChain](./PencilChain) 将 [249](./sum-pencil-rank.md) 第一节、[255](./sum-pencil-path.md) 第二节和 [260](./sum-pencil-flip.md) 第一节的算子推导分开。以下均从线性资料起算，余圈几何、满单值与霍奇断言仍依赖手证。

## 一　逐列恢复一枚秩一元

令 $n+2$ 张反射，每张取一枚标记排在表头。下标从零开始。用 [246](./sum-pencil-collision.md) 的 $H,V$，选定从 $H$ 回到满足球面关系的一余圈的任一线性截面。Lean 的 [Chart](./PencilChain/PcColumns.lean) 用 $T_i:H\to V$ 表示截面的第 $i$ 列，用 $R_i$ 表示此列原单值减恒等。代码中的 $P_i$ 是**两枚**相邻负线投影之积，即 249 的 $P_{i+1}P_{i+2}$，$U_i$ 是两列插入先复合该投影，$D_i=P_i(T_i-T_{i+1})$。下列条件给出接口。

* 截面读 $U_i v$ 与直接插入 $P_i v$ 的各列相差一个共同余边（eqn）。$U_iP_i=U_i$，$P_iR_i=P_i R_{i+1}$（ray 与 cob）。
* 删相应两列后其它原单值无共同不动向量（away）。给定 $P_iv=v$，可让一余圈在两列取 $v,0$，因而可从截面读到这两列再加余边（fill）。均由 246 最末段。

* 对 $i>n$ 取 $P_i=U_i=0$，只延续读列 $T_j,R_j$。从 $j=n+2$ 起把未选标记各读无限多次。这些标记每张只漏一枚，仍由球面关系给全部单值，重复后任意删两列也足。无穷列为编号便利，未添新的自由度。

[BasisInputs](./PencilChain/PcPair.lean) 用每槽任一组适应负线投影的基，$F$ 为张量基的坐标表，须为单射。$j$ 是每槽各取负线基向量的联合标号，$e$ 是相应联合基向量。两个相邻标号均对时保留、否则清零。Lean 不输入所有相邻投影公共像为一维，此步由 [pairLose](./PencilChain/PcAdjacent.lean) 与 [weight](./PencilChain/PcOne.lean) 给出。

任一对李括号封闭的线性空间 $L$ 含所有 $U_i D_i$，在特征零下，[rank_one](./PencilChain/PcPair.lean) 给出 $Z\in L$ 的像恰为 $K\cdot U_0e$ 且 $U_0e\ne0$。它导出局部 $D_iU_j$、平方零、压缩二重李括号、整条链的公共投影及真实像。246 的实际单值差为 $2U_iD_i$，平方零让每个 $U_iD_i$ 属于李代数，这一输入在包外。

## 二　带两端标记的原序与逆序

令 $f_i$ 是 255 中从零编号的 $N_i$。[mixed_path](./PencilChain/PcMixed.lean) 对任意长度 $n+2$、任意特征，证明在 $L$ 内确有
$$
                 f_0\cdots f_{n+1} \ \pm\ f_{n+1}\cdots f_0 .
$$
输入 $f_0\in L$，以后各 $f_i$ 或在 $L$，或使 $(1+f_i)L(1+f_i)\subset L$，后一种若在 $i=1$ 还要 $f_1f_0f_1=0$。各 $i\ge2$ 只需 $f_i f_0=f_0 f_i=0$。255 的两负两正次序及局部乘法给出 $i=1$ 的附加等式。定理不要求交换型步骤只有一次。两项非零、实际像与最后应取交替还是对称，仍由 255 的支撑和保型输入判别。

## 三　取得两张正号、一张负号的平方

[third](./PencilChain/PcReturn.lean) 用 $a^2:v\mapsto B(a,v)a$。$B$ 是特征零上非退化交替型，$s,g$ 为 260 的两枚单值，$r,u$ 为其伴随。$L$ 对李括号与 $s(-)r,g(-)u$ 封闭。输入 $N=d\,x^2+C\in L$，$d\ne0,\ sCr=C,\ sx=x+2y,\ gx=x,\ x\ne0$，以及
$$
             B(y,x)=B(gy,x)=0,\qquad B(y,gy)\ne0 .
$$

Lean 同时给出 $x^2,(sx)^2\in L$ 及 $x^2$ 的像恰是非零直线 $Kx$。取差 $A=(sx)^2-x^2,\ D=(gsx)^2-x^2$ 后，利用 $A^2=0$ 与 $ADA=B(sx,gsx) B(gsx,sx)(sx)^2$，直接用二重括号。$N$ 的张量分裂与实际给出 $s,g$ 的单值运动仍为 259–260 的手证。
