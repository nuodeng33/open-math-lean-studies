# 有序 B 原图、删列和奇次数推论的独立数学审计

**第三关在下述范围内通过。** 本次逐项核对了 [OrderedB](../OrderedB) 的 19 个 Lean 文件及 `independent.py`。按文件名的字典序拼接每件的 SHA-256、两个空格、纯文件名和 LF，再取 SHA-256，结果为 `4511bf9c270de212b53cedbf75eaad577b8d7c5fbdc5ce7be2cc00301ad3bd5f`。此处只审数学语义和算术证据，未计为第四关干净重建。

对照源为提交 `ebd7f53001554bc0566b20fc881f3adabeaf2797` 的 `MultiplicationBudget/degree32/synthesis/`。首要依据是 `inputs/five-d/verify.py` 第 92–108 行、`reflection-free-rows.md` 第 7–48、67–83 行、`b-parity.md` 第 5–23 行及 `five-audit.md` 第 99–100 行。另核对 [35 权模型](../Legacy4371/MatrixCertificates/MultiplicationRank32Model.lean)、[输出集合](../Legacy4371/MatrixCertificates/MultiplicationUpper.lean)、[同次稠密性](../Legacy4371/MatrixCertificates/MultiplicationDichotomy.lean) 的实际定义。

## 1. 参数次序与切片范围

下表用从零开始的原参数 \(\theta_i\)。`Raw.coefficients` 指 [Raw.lean](../OrderedB/Raw.lean) 中的 `coefficients`，有序图进入 `wire .product20` 后的完整对应如下。

|35 权槽|给入原量|检查点|
|---|---|---|
|0–1|\(\theta_0,0\)|四次式为 \(X^4+\theta_0X^3\)|
|2–5|\(\theta_2,\theta_1+1,\theta_3,\theta_1\)|八次门两二次权之差正好为 1|
|6–10|\(\theta_7,\theta_8,\theta_4,\theta_5,\theta_6\)|交换同一次乘法的操作数，不改变寄存器|
|11–17|\(\theta_{13},\theta_{14},\theta_{15},\theta_9,\theta_{10},\theta_{11},\theta_{12}\)|二十次门所用的十二次因子有自己的读出|
|18–26|\(\theta_{21},\ldots,\theta_{24},\theta_{16},\ldots,\theta_{20}\)|末门所用的十二次因子另占四槽|
|27–34|\(\theta_{25},\ldots,\theta_{32}\)|依次读出 \(1,X,X^2,U,V_0,Q,G,\mathrm{last}\)|

两处十二次因子从未交换取商。`raw_budget` 通过实际电路给出六乘法可实现及次数至多 32，`Top.raw_top` 给出
\[
[Y]_{32}=\theta_{32},\qquad [Y]_{31}=8\theta_0\theta_{32}.
\]
因此实首一中心输出的任一原像强迫 \(\theta_{32}=1,\theta_0=0\)。[Center](../OrderedB/Center.lean) 的 `centered_raw` 和 [Dominance](../OrderedB/Dominance.lean) 的 `reconstruct, centered_preimage` 确实保留全部其余 31 个槽。这里 \(u=\theta_{10},v=\theta_9\)，和十一行中记作 \(u\) 的八次常数坐标有不同含义。\(z=(\theta_1,\ldots,\theta_8,\theta_{11},\ldots,\theta_{31})\)，故 \(\alpha=z_9-z_{21}=\theta_{12}-\theta_{24}\)。原门末因子吸收读出常数后的 \(D\) 恰加 \(z_{28}=\theta_{31}\)。一般非首一输出加项应为 \(\theta_{31}/\theta_{32}\)，此包仅在切片上采用前式。

## 2. 漏列的实际影响

[Gates](../OrderedB/Gates.lean)、[Shift](../OrderedB/Shift.lean)、[Slice](../OrderedB/Slice.lean) 分别证明完整电路的位移、首一除法后的位移、残差图与真纤维的区别。记二十次门的八次因子为 \(J\)，令 \(\Delta=J(sX^2+rX)\)。直接展开得到
\[
Y(z,u+s,v+r)-Y(z,u,v)=D\Delta.
\]
\(D,J\) 都首一、次首项为零，因此原输出的 22、21 槽分别增加 \(s,r\)，更高槽不变。\(\deg\Delta\le10<12\)，故第二商 \(V\) 不变，第二余式 \(P\) 增加 \(\Delta\)。这同时给出 \(P_{10},P_9\) 分别增加 \(s,r\)，\(P_{11}\) 不变。由 \(D,V\) 确定的 \(W,L,h\) 也不变。原稿撤回的两行恰为
\[
 e_2=P_{10}+\alpha L_6=0,\qquad e_1=P_9-\alpha(V_6h-L_5)=0 .
\]
`freely` 与 `old_iff` 证明给定 \(z\) 后它们各固定一个坐标。没有反演 \(\alpha,h\)，所以其零值也覆盖。`reduceFiber` 根据目标的 22、21 槽回读 \(u,v\)，以 `recover z y = y` 保留其余输出等式。它给任一非平凡交换环上的**集合等价**，`fiber_card` 是 `Nat.card` 等式，未据此断言纤维有限或给出概形长度。

[Substitution](../OrderedB/Substitution.lean) 证明首一商余可与系数代换交换，故旧图的坐标确为多项式。[Generic](../OrderedB/Generic.lean) 中，两行都强制时 29 元足以参数化，任取 30 项输出有非零有理关系。只强制其中一行时也只用 30 个参数，故 31 项输出有非零关系。两个关系相乘给一个统一的非零多项式 \(q\)，在 \(q(y)\ne0\) 上每个真原像都满足 \(e_2e_1\ne0\)（域上）。Lean 原结论分别断言 \(e_2\ne0,e_1\ne0\)，对有零因子的非平凡 \(\mathbb Q\) 代数也成立。`on_open_targets` 自身允许无原像的目标，`missed_open_image` 进一步与真像开邻域相交，排除了空真值导致的误读。实像含开集同时说明中心化输出代数独立，因而在中心化几何泛点上两种单行切片已各自无解。

[Witness](../OrderedB/Witness.lean) 的第一点有 \(\alpha=1,h=-5,P_{11}=-5,e_2=-2,e_1=3\)。改 \((u,v)=(0,-2)\) 为 \((2,-5)\) 后落在旧图上。两点目标的 22 槽差 2，21 槽差 \(-3\)。它们证明切片内外均有完整 33 变量的正则点，不能相加作同一个目标的两支。也未证明旧切片自身是 31 维局部同构。

## 3. 正则性与独立复算

[Jet](../OrderedB/Jet.lean)、[Local](../OrderedB/Local.lean)、[OffPoint](../OrderedB/OffPoint.lean)、[SlicePoint](../OrderedB/SlicePoint.lean)、[Regular](../OrderedB/Regular.lean) 把 \(0,\ldots,32\) 上的采样导数 \(A\) 与系数导数 \(J_{\rm coeff}\) 通过 \(A=V_{\rm grid}J_{\rm coeff}\) 联系。`point true` 仅指定取样基点在切片上，参数扰动仍用全部 33 个方向。`sampled` 中的置换交换第 0、32 两行，故行列式需要负号。模 101 的范德蒙德行列式为 87，非零。随后通过整系数矩阵及实严格微分给出实局部开性，未把模素数的解数作为实次数。

|点 \((u,v)\)|\(\det A\bmod101\)|完整系数行列式|模 101|中心 31 阶行列式|模 101|
|---|---:|---:|---:|---:|---:|
|\((0,-2)\)|28|\(-3150445437360396000\)|99|\(393805679670049500\)|76|
|\((2,-5)\)|7|\(590801102700569520\)|50|\(-73850137837571190\)|19|

运行 `python3 -IB Monograph/OrderedB/independent.py` 得到上表系数行列式。其中心差分对八次以内精确，逐个参数沿四、八、十二、二十、三十二次门的次数上界依次为 1、2、3、5、8。另按附录的整数差商法独立复算了 2178 个采样导数和 2178 个矩阵乘积条目。每项均和封存 Lean 数据相同。表中中心行列式还可从高两行直接验证，沿末列再沿首列展开得 \(\det J_{\rm coeff}=-8\det J_{31}\)。

## 4. 函数域与原稿的泛型坐标环

[FunctionField](../OrderedB/FunctionField.lean) 使用 \(L=\mathbb Q(\theta_0,\ldots,\theta_{32})\)，\(K=\mathbb Q(F_0(\theta),\ldots,F_{32}(\theta))\subset L\)，\(N=[L:K]\)。这里 \(F_i\) 是完整 `raw` 的第 \(i\) 个系数。第一点的局部开性和独立实系数组的稠密性给出 `family_independent`。以 33 个独立输出达到超越次数上界，再用代数性与本质有限型推出 `degree_finite`，所以 `finrank` 的正值有依据。

原稿把 \(K_0=\mathbb Q(p_0,\ldots,p_{32})\) 上代入 \(F_i=p_i\) 的泛型坐标代数记作 \(L\)。这与上述定义相同，可直接证明。令 \(S=\mathbb Q[p]\setminus\{0\}\)，通过 \(p_i\mapsto F_i\) 把它看作 \(\mathbb Q[\theta]\) 的非零乘法集。消去独立的 \(p_i\) 后有
\[
 K_0[\theta]/(F_i-p_i)_i \cong S^{-1}\mathbb Q[\theta]\subseteq L.
\]
右边含 \(K\)，是有限维 \(K\) 向量空间的整子代数。任一非零元素的乘法为单射，故为满射，逆元也在其中。因此它是包含全部原参数的域，恰为 \(L\)。特征零使扩张可分。这段局部化比较是本次书面核对，包中直接使用函数域。没有额外除以因子置换群，也没有把某个 35 参数冗余图的次数拿来代替 \(N\)。

## 5. 奇数假设与 \(d(6)\)

[OddDegree](../OrderedB/OddDegree.lean) 的 `odd_extension` 在特征零有限域扩张中，给定 \(K\hookrightarrow\mathbb R\)，用复共轭作用在所有相容的 \(L\hookrightarrow\mathbb C\) 上。嵌入总数为 \([L:K]\)，奇数时必有不动嵌入，像位于 \(\mathbb R\)。`specify` 和 `label_value` 确保代数独立的实标签可逐一指定，`odd_raw` 随即得到全部原参数的实原像。这个证明只需要代数独立标签，无须另假设特殊实纤维的长度。

`independent_dense` 以可数个非零有理多项式的非零开稠密集和 Baire 定理得到实标签稠密性。代数独立迫使第 32 槽非零，`raw_budget` 的次数上界于是取等。故代数独立实标签都属于实系数空间中次数**恰为** 32、乘法至多六次的输出集合，取欧氏闭包得到 `SixDenseAt 32`。由 `dSix_eq_thirty_two_iff` 可用此推出 `dSix = 32`。逆否方向 `even_of_thirty` 也成立。

**边界。** 本包证明的是 \(\operatorname{Odd}(N)\Rightarrow d(6)=32\) 与 \(d(6)=30\Rightarrow\operatorname{Even}(N)\)。它没有断言偶数 \(N\) 足以判定 \(d(6)\)，也没有使用 \(N\) 偶作为隐含前提。一般目标到首一中心目标的平移等度、完整十一行和有序延拓的方案同构、两次反射的全部质量及 \(N\) 的实际奇偶仍需单独核验。上述正则性、漏列和奇次数推论都不依赖这些未形式化环节。

## 附录　整数差商复核

在仓库根目录用标准库 Python 3.10 以上、断言启用运行。采样点 \(x\) 非负，原始公式由加、乘和常数 1 构成。将参数同时换成 \(|\theta_i|+1\) 得扰动多项式全部系数绝对值之和的上界。取 \(h=10^{100}\)，验证此上界严格小于 \(h/2\)，于是整数差商模 \(h\) 的对称代表就是精确导数。证明无需插值公式，也不读包中 Python 的任何函数。

~~~python
from pathlib import Path
from math import prod
from hashlib import sha256
import re

root = Path("Monograph/OrderedB")
files = sorted([*root.glob("*.lean"), root/"independent.py"])
manifest = "".join(sha256(p.read_bytes()).hexdigest()+"  "+p.name+"\n" for p in files)
assert sha256(manifest.encode()).hexdigest() == "4511bf9c270de212b53cedbf75eaad577b8d7c5fbdc5ce7be2cc00301ad3bd5f"

def output(t, x):
    a = x*x
    b = x**4+t[0]*x**3
    c = (b+(t[1]+1)*a+t[2]*x)*(b+t[1]*a+t[3]*x)
    d = (c+t[4]*x+t[5]*a+t[6]*b)*(b+t[7]*x+t[8]*a)
    e = (d+t[9]*x+t[10]*a+t[11]*b+t[12]*c)*(c+t[13]*x+t[14]*a+t[15]*b)
    f = ((e+t[16]*x+t[17]*a+t[18]*b+t[19]*c+t[20]*d)
         *(d+t[21]*x+t[22]*a+t[23]*b+t[24]*c))
    return sum(t[i+25]*v for i, v in enumerate((1,x,a,b,c,d,e,f)))

def det(mat):
    a = [r[:] for r in mat]
    q = s = 1
    for k in range(32):
        j = next(i for i in range(k,33) if a[i][k])
        if k != j:
            s = -s
            a[k], a[j] = a[j], a[k]
        t = a[k][k]
        for i in range(k+1,33):
            for j in range(k+1,33):
                a[i][j], rest = divmod(t*a[i][j]-a[i][k]*a[k][j], q)
                assert rest == 0
        q = t
    return s*a[-1][-1]

def sample(t, x):
    h = 10**100
    assert 2*output([abs(y)+1 for y in t], x) < h
    base = output(t,x)
    row = []
    for j in range(33):
        v = t[:]
        v[j] += h
        c,r = divmod(output(v,x)-base,h)
        assert not r
        row.append((c+h//2)%h-h//2)
    return row

D = prod(j-i for j in range(33) for i in range(j))
assert D%101 == 87
for name,u,v in [("OffPoint",0,-2),("SlicePoint",2,-5)]:
    raw = (root/(name+".lean")).read_text(encoding="utf-8")
    def read(prefix):
        lines = re.findall(r"private def "+prefix+r"(\d+) : Fin 33 → F101 := !\[([,\d]+)\]",raw)
        assert [int(i) for i,_ in lines] == list(range(33))
        m = [list(map(int,line.split(","))) for _,line in lines]
        assert all(len(row)==33 for row in m)
        return m
    t = [0,2,-1,-2,-2,1,0,0,1,v,u,0,0,-1,2,-2,-1,0,-1,-1,1,-2,-2,-1,-1,-2,1,2,2,2,2,-2,1]
    A,L,U = map(read,("A","lData","uData"))
    rows = [sample(t,x) for x in range(33)]
    assert [[z%101 for z in row] for row in rows] == A
    assert all(sum(L[i][k]*U[k][j] for k in range(min(i,j)+1))%101 ==
               A[32-i if i in (0,32) else i][j] for i in range(33) for j in range(33))
    c,r = divmod(det(rows),D)
    assert not r and c%8 == 0
    s = -prod(L[i][i]*U[i][i] for i in range(33))
    assert s%101 == D*c%101
    print(name,s%101,c,c%101,-c//8,(-c//8)%101)
~~~
