import PairMirror

/-! At most one new rank-one update followed by one old transformation
suffices for any test nonzero on the old kernel. -/
namespace PairDepth
open PairKernel PairMirror
variable {K E I G : Type*} [Field K] [AddCommGroup E] [Module K E]
  {o : Old K E I G} (p : Data o)

def groupSteps (o : Old K E I G) : Prop :=
  (∃ g, ∀ x, o.T g x = x) ∧ (∀ g h, ∃ k, ∀ x, o.T k x = o.T g (o.T h x))

def unseen (o : Old K E I G) (L : Submodule K E) : Submodule K E :=
  ⨅ g, L.comap (o.T g)

theorem mem {L : Submodule K E} {x : E} :
    x ∈ unseen o L ↔ ∀ g, o.T g x ∈ L := by
  simp only [unseen,Submodule.mem_iInf,Submodule.mem_comap]

theorem below (g : groupSteps o) (L : Submodule K E) : unseen o L ≤ L := by
  intro x hx
  obtain ⟨e,he⟩ := g.1
  simpa only [he] using mem.mp hx e

theorem stable (g : groupSteps o) (L : Submodule K E) : Stable o.T (unseen o L) := by
  intro h x hx
  apply mem.mpr
  intro j
  obtain ⟨k,hk⟩ := g.2 j h
  rw [← hk]
  exact mem.mp hx k

theorem oldFixed (g : groupSteps o) {L : Submodule K E}
    (hm : ¬LinearMap.ker o.p ≤ L) {x : E} (hx : x ∈ unseen o L) (j : G) :
    o.T j x = x := by
  by_contra he
  exact hm ((spread o (stable g L) hx he).trans (below g L))

theorem update {L : Submodule K E} (i : I) {x : E} (hx : x ∈ L)
    (ha : act p i x ∈ L) (h : o.form x (p.a i) ≠ 0) : p.a i ∈ L := by
  have hh := L.sub_mem ha hx
  rw [act,add_sub_cancel_left] at hh
  have hz := L.smul_mem (p.weight i * o.form x (p.a i))⁻¹ hh
  rwa [inv_smul_smul₀ (mul_ne_zero (p.unit i) h)] at hz

variable [Fintype I]

theorem two (g : groupSteps o) {L : Submodule K E} (hm : ¬LinearMap.ker o.p ≤ L)
    {x : E} (hn : x ≠ 0) :
    (∃ j, o.T j x ∉ L) ∨ (∃ i j, o.T j (act p i x) ∉ L) := by
  by_contra h
  push Not at h
  have hx := mem.mpr h.1
  obtain ⟨i,hi⟩ := detect p x (oldFixed g hm hx) hn
  have hax := update p i hx (mem.mpr (h.2 i)) hi
  obtain ⟨j,hj⟩ := mobile p i
  exact hj (oldFixed g hm hax j)

def updateLinear (i : I) : E →ₗ[K] E where
  toFun := act p i
  map_add' := by
    intro x y
    simp only [act,map_add,LinearMap.add_apply,mul_add,add_smul]
    rw [add_add_add_comm]
  map_smul' := by
    intro c x
    simp only [act,map_smul,LinearMap.smul_apply,smul_eq_mul,RingHom.id_apply,
      smul_add,smul_smul]
    rw [mul_left_comm]

theorem pull (L : Submodule K E) (hl : L ≠ ⊤) (hm : LinearMap.ker o.p ≤ L) :
    ∃ i, ¬LinearMap.ker o.p ≤ L.comap (updateLinear p i) := by
  by_contra! h
  apply hl
  apply Submodule.eq_top_iff'.mpr
  intro x
  have ha (i : I) : p.a i ∈ L := by
    have hd := pairDiff p i
    exact update p i (hm hd) (h i hd) (meets p i)
  have hL : lift p (o.p x) ∈ L := L.sum_mem fun i _ => L.smul_mem _ (ha i)
  simpa using L.add_mem (hm (residual p x)) hL

theorem three (g : groupSteps o) (L : Submodule K E) (hl : L ≠ ⊤)
    {x : E} (hn : x ≠ 0) :
    (∃ j, o.T j x ∉ L) ∨ (∃ i j, o.T j (act p i x) ∉ L) ∨
      (∃ i j, act p i (o.T j x) ∉ L) ∨
      (∃ i j k, act p i (o.T j (act p k x)) ∉ L) := by
  by_cases hm : LinearMap.ker o.p ≤ L
  · obtain ⟨i,hi⟩ := pull p L hl hm
    rcases two p g hi hn with h|h
    · obtain ⟨j,hj⟩ := h
      exact Or.inr (Or.inr (Or.inl ⟨i,j,hj⟩))
    · obtain ⟨k,j,hj⟩ := h
      exact Or.inr (Or.inr (Or.inr ⟨i,j,k,hj⟩))
  · rcases two p g hm hn with h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

end PairDepth
