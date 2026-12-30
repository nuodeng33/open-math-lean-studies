import LedgerClone

namespace ParallelTrace
open Finset
noncomputable section

variable {C I : Type*} [Fintype C] [Fintype I]
def one (f : I → C) (d : I → ℤ) (s : Set C) (L : ℤ) : Prop :=
  ∃ t : I → ℤ, (∀ i, f i ∉ s → t i = 0) ∧ lengthOf t ≤ L ∧
    charge d t = 0 ∧ t ≠ 0

variable [DecidableEq C] {f : I → C} {d : I → ℤ} {s : Set C} {K L : ℤ}

omit [Fintype C] in
theorem oneExists (h : cross f d s L) : one f d s L := by
  obtain ⟨t,ht,hb,he,x,hx⟩ := h
  refine ⟨t,ht,hb,he,?_⟩
  rintro rfl
  simp [sector] at hx

omit [Fintype C] in
theorem solo (h : one f d s L) (hl : L ≤ K) :
    cross f d s L ∨ ∃ c, one f d {c} K := by
  classical
  obtain ⟨t,ht,hb,he,hn⟩ := h
  by_cases hx : ∃ x, sector f d t x ≠ 0
  · exact Or.inl ⟨t,ht,hb,he,hx⟩
  right
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  let v (j : I) := if f j = f i then t j else 0
  refine ⟨f i,v,?_,?_,?_,?_⟩
  · intro j hj
    exact ite_eq_right hj
  · apply le_trans _ (hb.trans hl)
    apply sum_le_sum
    intro j _
    by_cases h : f j = f i
    · simp [v,h]
    · simp [v,h]
  · have h : sector f d t (f i) = 0 := by_contra fun h => hx ⟨f i,h⟩
    simpa only [charge,v,mul_ite,mul_zero,sector] using h
  · intro hv
    exact hi (by simpa [v] using congrFun hv i)

omit [Fintype C] in
theorem noSolo (hl : L ≤ K) (hn : ∀ x, ¬one f d {x} K) :
    cross f d s L ↔ one f d s L := by
  refine ⟨oneExists,fun h => ?_⟩
  exact (solo h hl).resolve_right (fun ⟨x,hx⟩ => hn x hx)

end
end ParallelTrace
