# 45 维计数中的 17 张有限域图

对应 [NIL-PAIRS-44-CHECK](https://github.com/nuodeng33/open-math-lean-studies/blob/3ffef6aeef231580e742e9387df715ab2098bb6a/MultiplicationBudget/general-degree/NIL-PAIRS-44-CHECK.md) 的五标记与补偿例。原始数据只保留 17 个 39 元点和三个核方向，见 [seeds.json](seeds.json)。坐标依次为 11 个共享参数、13 个截距、13 个斜率、$\sigma,\pi$，与 `StructureCompetition.Marks45.unpack` 相同。

这是为 Lean 准备的整数证书和复算。以下结论限于两个素域中的给定点。实代数分支的特化、严格不等式、邻域内的穷尽性和实解的存在性均须另证。

## 复算

在仓库根目录执行下列命令。主程序只用 Python 3.10 以上的标准库，须保留断言。省去 `--emit` 也会执行全部核对。指定的输出文件必须尚未存在。

```sh
D=Monograph/Audit/PairCharts45
work=$(mktemp -d)
python3 -IB "$D/check.py" --emit "$work/matrices.json"
```

[check.py](check.py) 在
$$
 \mathbf F_p[t,U,e,v]/(U^4,e^3,v^2-\sigma v+\pi)
$$
中直接代入两臂的仿射参数。先计算 $xN^2+NM+vM^2$ 加读出，再对 $v$ 作首一长除，得到 $G+v(F+a_G G)$。$\sigma,\pi$ 与其余参数同时扰动。每次以 $z+e\,d$ 代入，读取 $e$ 和 $e^2$ 的系数。后者是二阶导数的一半。输出依次为 3 至 42 中除 4 以外的 39 行和四个纯形状行。行 $4i+j$ 读取 $t^iU^j$，形状按 $t^4,t^3,t^2,t$ 排列。

每个点都核对共同目标、纯五次因子、位置及共享臂的一致性、第四门枢轴和分裂式非零。素域中的非零没有实数正负号含义。每个待逆矩阵都核对左右两种乘积。

|素数|检验|实测结果|
|---|---|---|
|1583|五个标记的十条割线|十个 39 阶雅可比都可逆，行列式依次为 366、664、85、343、534、127、464、1206、1161、1429|
|1583|前三列上的形状差|45 对法向量均独立，120 个三元组中有 100 个独立|
|101|无穷重标记、三个混合对、三个有限对|重标记行列式 9。三个混合点原秩均为 38，以核方向的二次项替换第 37 列后行列式为 83、37、27。有限对行列式为 80、2、97。下标从零起算|
|101|法向量和形状分离|前四列子式为 20，加入 $\sigma$ 后前五列子式为 5。七个分支的 21 对形状差在指定切向限制下仍非零|

输出文件中的 `derivative` 保存原 43 行导数，`inverse` 是 39 行方阵的逆。混合点的 `inverse` 使用替换后的方阵，`second_coefficient` 保留替换前另算的 43 项。`shape` 为四个形状行右乘该逆后取九个三次目标列，混合点使用相应的二次形状列。`normal` 是逆矩阵中选中的坐标行限制到九列，只有补偿例的前四个分支将其用作法向。矩阵记录为 185,390 字节，SHA-256 为 `ee0ca275f9c24fd1f6148f12bbf60a860362ff1fc5dc8f9ff9c65193b4665674`。

## 与研究稿对照

额外对照需要本地的研究提交和 `python-flint`。下列步骤沿用上面的临时目录。两份研究脚本只在核对固定摘要后导入，表中点的来源可重建。

```sh
rev=3ffef6aeef231580e742e9387df715ab2098bb6a
for f in nil_pairs44_direct.py nil_secant44_direct.py
do
  git show "$rev:MultiplicationBudget/general-degree/$f" > "$work/$f"
done
python3 -B "$D/extract.py" "$work" > "$work/seeds.json"
cmp "$D/seeds.json" "$work/seeds.json"
python3 -B "$D/compare.py" "$work" "$work/matrices.json"
```

[extract.py](extract.py) 仅从原脚本取候选坐标和核方向。[compare.py](compare.py) 再将商环计算与原稿的插值检验逐项比较。Python 3.14.4 和 python-flint 0.9.0 下，$17\cdot43\cdot39=28\,509$ 项一阶导数、$3\cdot43=129$ 个二次项及所有上述形状矩阵、法向行和行列式完全一致。
