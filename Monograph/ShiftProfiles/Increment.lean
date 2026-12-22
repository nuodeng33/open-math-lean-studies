module

public import ShiftProfiles.Shift

@[expose] public section
namespace MultiplicationBudget.ShiftProfiles
open Polynomial CutRanks Variations
noncomputable section

open Module Submodule ReverseBounds

variable {K : Type} [Field K] {V : Space K} {n r j : ℕ}

lemma width_mono (hv : FiniteDimensional K V) (h : j ≤ r) :
    width V j ≤ width V r := by
  have := shifted hv r
  exact Submodule.finrank_mono (shift_mono _ h)

lemma width_step (hv : FiniteDimensional K V) (nz : V ≠ ⊥) (j : ℕ) :
    width V j + 1 ≤ width V (j+1) := by
  have fj := shifted hv j
  have fn := shifted hv (j+1)
  obtain ⟨D,piv,_⟩ := finite_pivots fj
  obtain ⟨p,hp,np⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nz
  have ne : D.Nonempty := ⟨_,piv.mem (shifts _ j hp) np⟩
  obtain ⟨q,hq,nq,eq⟩ := (piv _).mp (D.max'_mem ne)
  have miss : X*q ∉ shift V j := by
    intro hit
    have le : (X*q).natDegree ≤ D.max' ne := D.le_max' _ (piv.mem hit (mul_ne_zero X_ne_zero nq))
    rw [natDegree_mul X_ne_zero nq,natDegree_X,eq] at le
    omega
  have inc : BudgetAsymptotics.Circuit.adjoin (shift V j) (X*q) ≤ shift V (j+1) :=
    sup_le (shift_mono _ (Nat.le_succ j)) ((Submodule.span_singleton_le_iff_mem ..).mpr
      (shift_map ⟨q,hq,rfl⟩))
  have le := Submodule.finrank_mono inc
  rw [adjoin_rank miss] at le
  exact le

lemma width_concave (hv : FiniteDimensional K V) (j : ℕ) :
    width V (j+2) + width V j ≤ 2*width V (j+1) := by
  have old : Bound (shift V (j+1)) (width V (j+1)) := ⟨shifted hv _,le_rfl⟩
  obtain ⟨T,eq,_,ht,_⟩ := relative_complement old (shift_mono V (Nat.le_succ j))
  let g := LinearMap.mulLeft K (X:K[X])
  have sub : shift V (j+2) ≤ shift V (j+1) ⊔ T.map g := by
    rw [shift_step]
    apply sup_le le_sup_left
    conv_lhs => rw [←eq,Submodule.map_sup]
    exact sup_le (shift_map.trans le_sup_left) le_sup_right
  have := ht.finite
  have bg : Bound (T.map g) (width V (j+1) - width V j) :=
    ⟨inferInstance,(Submodule.finrank_map_le g T).trans ht.le⟩
  have he : width V (j+2) ≤ width V (j+1) + (width V (j+1)-width V j) :=
    ((old.sup bg).mono sub).le
  have le : width V j ≤ width V (j+1) := width_mono hv (Nat.le_succ j)
  omega

lemma width_marginal (hv : FiniteDimensional K V) (j : ℕ) :
    (j+1) * width V (j+1) ≤ (j+2)*width V j := by
  induction j with
  | zero =>
    have old : Bound (shift V 0) (width V 0) := ⟨shifted hv _,le_rfl⟩
    have := old.finite
    let g := LinearMap.mulLeft K (X:K[X])
    have bg : Bound ((shift V 0).map g) (width V 0) :=
      ⟨inferInstance,Submodule.finrank_map_le g _⟩
    have he : width V 1 ≤ width V 0 + width V 0 := by
      rw [width,shift_step]
      exact (old.sup bg).le
    simpa only [zero_add,one_mul,two_mul] using he
  | succ j ih =>
    have hc := width_concave hv j
    nlinarith only [ih,Nat.mul_le_mul_left (j+1+1) hc,hc]

end
end MultiplicationBudget.ShiftProfiles
