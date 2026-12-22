# 第八章二进制精度根式判号的独立数学复审

## 范围与结论

按研究稿 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的
`StructureCompetition/CUBIC-MENUS.md` §3 与同目录 `cubic_menu.py` 比对。代码固定在独立 Git 快照的 `StructureCompetition/Lean` 子树
`b08ea3761063d117a3b4e85fb89c832bbd29c674`，本次核读
`StructureCompetition/Lean/StructureCompetition/CubicArithmetic/` 下表九个文件及
`StructureCompetition/Lean/check_cubic_lean.py`。研究稿和复审快照的原 Python 算法 blob 同为
`0da358b6d4dc2518707ee2b2dbb64cc871c861f6`。

从已解析的数值输入至有理根式比较、求解器返回值、最短菜单的数学接口，未发现断点。终止证明涵盖相消为零以及任意接近零的非零值。下述结论不含字符串分析、系统资源上限或对 Python 解释器的形式验证。独立复审包括下面的精确算术测试，未重复主验的 Lean 编译和检查器重放。

| 文件 | Git 对象前缀 | 本次重点 |
|---|---|---|
| SquareClasses | 5f2e9ff1c3e0 | 非零平方根的符号特征及其线性独立性 |
| IntegerRoots | b24550dd0307 | 自然数平方判据与有理比例，两种数域间的转运 |
| Grouping | 465b0c9fc09c | 分组不变量、读值守恒和全零判据 |
| Clear | d93938464750 | 正最小公倍数及整数化 |
| GridBounds | 8e2b717fdad7 | 整数网格、带符号端点、总宽度 |
| DyadicLoop | 2fed36f12e2e | 精度翻倍、非零输入的终止与判号 |
| RadicalSign | 5fa70156b8a8 | 相消分支、三种结果的充要条件 |
| DyadicOracle | d6ea93c7f93b | 四个判定、整个求解器与游戏层的等式 |
| Driver | 65d75d1a68ee | 选项顺序、输入语言与测试边界 |
| check_cubic_lean.py | ea42b370f13e | 两个比较器、预算、端点、连边和阈值三点 |

## 独立推导与接口核对

1. 对 \(r,v>0\)，\(\sqrt r/\sqrt v\) 有理当且仅当 \(rv\) 是自然数平方，且匹配时 \(\sqrt r=(\operatorname{isqrt}(rv)/v)\sqrt v\)。这样无需分解整数。Lean 的分组会跳过零系数和零根号。Python 契约使用正整数根号，游戏层各有效尾长均为正，常数用根号 1。Lean 额外支持零根号，不能把任意含零根号的列表交给原 Python 再声称两个程序完全同域。
2. 设 \(K\) 为 \(\mathbb C\) 中 \(\mathbb Q\) 的代数闭包。任一非零平方根 \(x\) 定义特征 \(\chi_x(g)=g(x)/x\)，它取值 \(\pm1\)。特征相同则两根之比对所有自同构不变，在 \(\mathbb Q\) 中。不同平方类因此给不同特征。把有理线性关系逐个施以 \(g\)，得到系数为 \(c_i x_i\) 的特征关系，乘法特征的线性独立性迫使每个 \(c_i=0\)。该证明同时容许平方类之间的乘法依赖，例如 \(2,3,6\)。只须根号代表值两两异类，无须假设能任意独立翻转所有给定根号。
3. 分组代表按出现次序保留。中途某一组系数相消时仍可以接收后续同类项。全组为零等价于读值零，特别包含空表。否则以正公倍数 \(d\) 清分母，整数系数和恰是原和的 \(d\) 倍；零系数可删除。这里的自然数整除已由最小公倍数覆盖性保证。
4. 对正整数精度 \(D\) 和 \(a=\lfloor D\sqrt r\rfloor\)，若 \(a^2=D^2r\)，两端都是 \(a\)，否则上端为 \(a+1\)。负整数系数乘区间必须交换两端，代码的 min 与 max 正好完成此步骤。总宽度至多为整数系数绝对值之和 \(W\)，与 \(D\) 无关。若读值 \(R\ne0\)，一旦 \(D|R|>W\)，总区间严格处于零的一侧。\(D=2^{16\cdot2^n}\) 给 Python 的起始 16 位及位数倍增，且 \(D^2r\) 等于相应的左移。终止使用存在的阈值构造递减量，运行时无需知道 \(R\) 或阈值。区间只触到零时继续迭代是必要的。
5. `read_expand` 将每个质量项的常数和根式均展开，`same_test` 将非负比较对应到排除 .lt，等号判真。步进比较取后项减前项，恰与 Python 取前项减后项且判断非正相容。绑定步同时比较两边尾长，一端、双端都对阈值 1 作比较。`same_mass`、`same_oracle`、`same_solve` 为函数等式，覆盖正阈值贪心和零阈值的精确覆盖分支。默认命令执行原递归平方比较器，使用 `--dyadic` 才会选择本文复审的入口。
6. `dyadic_game` 复用既有 `solve_game`，需要 \(n>0,j\ge1,a>0,b=2a^3,w\ge0\)，指数限于 1、2。集合须紧且夹于单位球面与闭单位球之间。成功输出严格递增，长度等于去重后的基数且不超过预算，误差不超过阈值；对每个正预算 \(k\)，最优误差可达阈值当且仅当输出长度不超过 \(k\)。没有声称最短列表唯一。`height_has_parameter` 给正有理高度对应的实参数存在性。Driver 可把预算零交给求解器，该次输入不由 \(j\ge1\) 的游戏定理覆盖。Driver 限自然数和非负整数分数文本，分母必须正，批量输入按空格拆分；原 Python 的 Fraction 可接收更多文本形式。

## 独立复算

以下片段从仓库根运行，需保留固定提交对象和 Python 断言。只读取原始 Python 定义。对 \(a+b\sqrt2+c\sqrt3+d\sqrt6\) 用二次域的两次有符号比较构造独立判号器。覆盖 6561 个四元组，另插入非平凡的同类抵消项。结果负 3280、零 1、正 3280。四个先相消再加入同类项的表都判零。八档 Pell 近抵消各取正负两个方向均正确，最大整数首项为 2544 位。

对 \((n,t,b)=(9,2,1/11)\)，边 \((0,5)\) 在 \(w=14/33\) 有尾长 \(1,4\)，质量和 \(289/1089+800/1089=1\)。在等号、减 \(10^{-18}\)、加 \(10^{-18}\) 的顺序下，原 Python 的边位为真、假、真，三个最短列表均为 \([3,8]\)。因此单看菜单无法检出这条边上的等号错误。冻结脚本的 `--audit` 正好另外核对了该位。脚本存有 600 个完整小规模实例、27800 条边和逐例预算边界的检查；本页没有把脚本的这些覆盖数字列作自己已重新执行的结果。

~~~python
from fractions import Fraction as Q
from itertools import product
import subprocess,hashlib
rev="084c682fdabdd61b3dacb44b6bfecb195a22f322"
data=subprocess.check_output(['git','show',rev+':StructureCompetition/cubic_menu.py'])
pkg={'__name__':'cubic_referee'}
exec(compile(data,'cubic_menu.py','exec'),pkg)
rad= pkg['radical_sign']
def sg(x): return int(x>0)-int(x<0)
def s2(a,b):
    if a*b>=0:return sg(a+b)
    return sg(a)*sg(a*a-2*b*b)
def s23(a,b,c,d):
    x=s2(a,b)
    y=s2(c,d)
    if x*y>=0:return sg(x+y)
    return x*s2(a*a+2*b*b-3*c*c-6*d*d,2*a*b-6*c*d)
bins={-1:0,0:0,1:0}
for a,b,c,d in product(range(-4,5),repeat=4):
    terms=[(Q(n,2),4*r) for n,r in zip((a,b,c,d),(1,2,3,6))]
    terms+=[(Q(2,5),75),(-2,3),(Q(7,9),162),(-7,2)]
    expect=s23(a,b,c,d)
    assert rad(terms)==expect
    bins[expect]+=1
for r in (1,2,3,6):
    assert rad([(2,r),(-1,4*r),(7,9*r),(-21,r)])==0
for n in (1,2,5,50,200,501,1000,2001):
    x,y=1,0
    for j in range(n):x,y=x+2*y,x+y
    assert x*x-2*y*y==(-1)**n
    for sig in (-1,1):
        assert rad([(x*sig,1),(-y*sig,2)])==sig*(-1)**n
print('bins',bins,'pell bits',x.bit_length(),'source',hashlib.sha256(data).hexdigest())
for d in [0,-1,1]:
    c=pkg['Cubic'](9,2,Q(1,11),Q(14,33)+Q(d,10**18))
    print(d,c.edge(0,5),list(c.menu()))
~~~
