# 第五章　输入线和同一估值环下的延续

**第三关通过。** 对象为六个 Lean 源和 `check.py`，文件名到 SHA-256 的紧凑排序 JSON 摘要为 `a0a7e7a4aa014962f6cdcc786b6d08696d4512da0cf59875b671f879415f6b90`。对照 [LOCAL-FLAG 的普通与特殊选择](https://github.com/nuodeng33/open-math-lean-studies/blob/084c682fdabdd61b3dacb44b6bfecb195a22f322/MultiplicationBudget/general-degree/LOCAL-FLAG.md) 及 [PROB-PACK §1](https://github.com/nuodeng33/open-math-lean-studies/blob/084c682fdabdd61b3dacb44b6bfecb195a22f322/MultiplicationBudget/general-degree/PROB-PACK.md)。单门秩和费用估计沿用 [LocalFlags](LOCAL_FLAGS_REFEREE.zh.md)。本次重点是输入槽位和记录的量词。

## 逐项核查

1. 取任意合法路线 $P$、时刻 $i<n$ 和已指定的有理估值环 $O$ 及其当前记录 $D$。代码按零起点计门且表中含零。旧的正主元个数为 $i+1$。计费集合中缺和部分要求 $0<v<b$，截断使用 $\min(b,z-a)$ 的自然数减法，故 $z\le a$ 时允许的正主元集合为空。
2. `Choice` 将本次的新增主元、输入次数之和、两条输入线以及下一张表保存在一组存在量词里。$z\notin D$，但 $a+b$ 可以是旧主元。交换两槽时同时交换次数标签，原始 $P.f,P.g$ 仍分别读出，特别不能把两条线选自两次不同的特化。
3. `Above` 的作用域是冻结方向确定的基环与零理想。`Preserves` 涵盖每个 $j\le i$ 的已记表和每个 $j<i$ 的已记有序输入线。先前系数在较小的冻结方向上仍不变，因此这些记录在后选环 $B$ 中保持。没有使用 $O$ 全体元素都必须在 $B$ 中的额外假设。
4. 在 $B$ 中，由当前主元表和两列的 `Leading` 得两原始向量各自按主元系数除后的次数。核查直接展开 `Degree` 为所有系数整、高行落入非单位理想、指定行是单位。故记录的主元是归一化特化后的真实次数。对于随后的每个 $i<j<n$，在同一 $B$ 重新使用 `Trail.records` 和 `Trail.next`，可同时恢复两次输入的归一化次数。最后一门 $i+1=n$ 时仍有终点表，后续门陈述为空。
5. 分别固定普通选择和特殊选择的两份预算 $p,q$，满足 $\ell+p+q\le c_i$。先选 $F$，对每个 $x\in F$ 可再选 $G_x$。当 $m>c_i-\ell$，两表均非空，包外引理 `nonvacuous` 直接推出至少一对可用输入。每个允许对有自己的 $B$ 和完整记录列，在该列中旧表和新和数一直保留到末端。没有把所有允许对的存在性合并为同一个共同后缀。

这验证的是当前可达记录上的选择和完整延续。几何原稿的分量选择通过上游估值和微分秩方法替代，未把单个选择的性质推及任意未记录的退化。

## 包外复验

以下 UTF-8、LF、末尾一个换行的 `External.lean` 的 SHA-256 为 `b1f00df6ae62f0a34dd7a7f4cc74f3d42830184010ae667d852c54bb7e7a4574`。在包含上游和本包的路径中，Lean 4.37.1 以 `--trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false` 编译，通过 `leanchecker -v External`。四项公理打印均为标准三项。

```lean
import RecordedFlags.Main

namespace ExternalReview
open MultiplicationBudget
open CutRanks Variations Specialization LocalFlags ProjectiveSections RecordedFlags Polynomial Finset

variable {K : Type} [Field K] [CharZero K] {P : Route K} {n r i a b z : ℕ}
    {O : ValuationSubring K} {D : Finset ℕ}

def exactRows (B : ValuationSubring K) (f : K[X]) (a : ℕ) :=
  let p := (f.coeff a)⁻¹ • f
  (∀ j, p.coeff j ∈ B) ∧ (∀ j, a < j → p.coeff j ∈ B.nonunits) ∧ p.coeff a ∉ B.nonunits

omit [CharZero K] in
lemma exact_of_degree {B : ValuationSubring K} {f : K[X]} (h : Degree B (normalize f a) a) :
    exactRows B f a := ⟨h.integral,h.high,h.unit⟩

def realized (P : Route K) (n i : ℕ) (O : ValuationSubring K) (D : Finset ℕ) (a b : ℕ) :=
  ∃ (B : ValuationSubring K) (V : ℕ → Finset ℕ),
    Rational B ∧ Above O (P.freeze ⊤ i) B ∧
    (∀ j ≤ i, ∀ E, Record P j O E → Record P j B E) ∧
    (∀ j < i, ∀ E x y, operands P j O E x y → operands P j B E x y) ∧
    ((exactRows B (P.f i) a ∧ exactRows B (P.g i) b) ∨
     (exactRows B (P.f i) b ∧ exactRows B (P.g i) a)) ∧
    (∀ j, i < j → j ≤ n → Record P j B (V j) ∧ D ⊆ V j ∧ a+b ∈ V j) ∧
    ∀ j, i < j → j < n → ∃ u v w : ℕ, exactRows B (P.f j) u ∧ exactRows B (P.g j) v ∧
      w ∉ V j ∧ V (j+1) = insert w (V j) ∧ u+v ∈ V (j+1)

theorem one_ring (valid : P.Valid r n) (h : RecordedFlags.complete P i n O D a b z) :
    realized P n i O D a b := by
  obtain ⟨_,_,B,V,ext,rat,kept,now,_,trail,carry⟩ := h
  refine ⟨B,V,rat,ext,kept.tables,kept.slots,?_,?_,?_⟩
  · rcases now with ⟨_,f,g⟩ | ⟨_,f,g⟩
    · exact Or.inl ⟨exact_of_degree f,exact_of_degree g⟩
    exact Or.inr ⟨exact_of_degree f,exact_of_degree g⟩
  · exact fun j low high => ⟨trail.records j low high,carry j low high⟩
  intro j low high
  obtain ⟨u,v,w,hp,hw,add,inc⟩ := trail.next j low high
  obtain ⟨f,g⟩ := hp.degree valid high (trail.records j low high.le)
  exact ⟨u,v,w,exact_of_degree f,exact_of_degree g,hw,add,inc⟩

theorem lists (valid : P.Valid r n) (hi : i < n) (rat : Rational O)
    (old : Record P i O D) :
    ∃ a b z p q : ℕ, b ≤ a ∧ z ∉ D ∧ a+b ∈ insert z D ∧
      realized P n i O D a b ∧ charge D a b z + p + q ≤ P.loss ⊤ i ∧
      let S := D.filter fun k => 0 < k ∧ k ≤ min b (z-a)
      ∃ F ⊆ S, S.card ≤ F.card + p ∧
        ∀ x ∈ F, ∃ G ⊆ S, S.card ≤ G.card + q ∧
          ∀ y ∈ G, realized P n i O D x y := by
  obtain ⟨a,b,z,p,q,sel,h,fee,F,sub,size,all⟩ := recorded valid hi rat old
  refine ⟨a,b,z,p,q,sel.order,h.1,h.2.1,one_ring valid h,fee,F,sub,size,?_⟩
  intro x hx
  obtain ⟨G,g,c,allG⟩ := all x hx
  refine ⟨G,g,c,?_⟩
  intro y hy
  obtain ⟨u,hu⟩ := allG y hy
  exact one_ring valid hu

theorem nonvacuous (valid : P.Valid r n) (hi : i < n) (rat : Rational O)
    (old : Record P i O D) :
    ∃ a b z : ℕ, realized P n i O D a b ∧
      let e := P.loss ⊤ i - charge D a b z
      let S := D.filter fun k => 0 < k ∧ k ≤ min b (z-a)
      e < S.card → ∃ x ∈ S, ∃ y ∈ S, realized P n i O D x y := by
  obtain ⟨a,b,z,p,q,_,_,_,real,fee,F,sub,size,all⟩ := lists valid hi rat old
  refine ⟨a,b,z,real,?_⟩
  dsimp only
  intro many
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < F.card by omega)
  obtain ⟨G,g,c,ok⟩ := all x hx
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < G.card by omega)
  exact ⟨x,sub hx,y,g hy,ok y hy⟩

#print axioms nonvacuous
#print axioms one_ring
#print axioms lists
#print axioms recorded
end ExternalReview
```
