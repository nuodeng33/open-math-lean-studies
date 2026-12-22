module

public import ShiftProfiles.Score

@[expose] public section
namespace MultiplicationBudget.ShiftProfiles
open Polynomial CutRanks Variations
noncomputable section

open Module Submodule

variable {K : Type} [Field K] {V W U : Space K} {m n a r h : ℕ} {g : K[X]}

lemma overlap (gn : g ≠ 0) (height : a ≤ g.natDegree) (S : Space K) :
    finrank K ↥(S.map (LinearMap.mulLeft K g) ⊓ low K (a+r)) ≤ r+1 := by
  let f := LinearMap.mulLeft K g
  have sub : S.map f ⊓ low K (a+r) ≤ (low K r).map f := by
    rintro p ⟨⟨q,hq,rfl⟩,mem⟩
    refine ⟨q,mem_low.mpr ?_,rfl⟩
    by_cases zero : q = 0
    · rw [zero,natDegree_zero];omega
    have le := mem_low.mp mem
    change (g*q).natDegree ≤ a+r at le
    rw [natDegree_mul gn zero] at le
    omega
  have := (low_bound K r).finite
  have le := Submodule.finrank_mono sub
  rw [show finrank K ↥((low K r).map f) = finrank K (low K r) from rank_image _ gn,low_dim] at le
  exact le

lemma rank_difference (j v u : Space K) (fj : FiniteDimensional K j)
    (fv : FiniteDimensional K v) (fu : FiniteDimensional K u)
    (sub : j ≤ v ⊔ u) :
    finrank K j + finrank K ↥(v ⊓ u) ≤ finrank K v + finrank K ↥(j ⊓ u) := by
  have le := Submodule.finrank_mono (sup_le sub le_sup_right)
  have h₁ := finrank_sup_add_finrank_inf_eq j u
  have h₂ := finrank_sup_add_finrank_inf_eq v u
  omega

lemma multiply_response (le : h ≤ r)
    (incl : ∀ p ∈ V, g*p ∈ shift W h ⊔ low K h) (a : ℕ) :
    (shift V (r-h)).map (LinearMap.mulLeft K g) ≤ shift W r ⊔ low K (a+r) := by
  have mul : (shift W h ⊔ low K h) * low K (r-h) ≤ shift W r ⊔ low K (a+r) := by
    rw [Submodule.sup_mul,shift,shift,mul_assoc]
    have low' := low_product K h (r-h)
    rw [Nat.add_sub_of_le le] at low'
    exact sup_le_sup (mul_le_left low') (low'.trans (low_mono (by omega)))
  apply Submodule.map_le_iff_le_comap.mpr
  apply Submodule.mul_le.mpr
  intro p hp q hq
  rw [Submodule.mem_comap,LinearMap.mulLeft_apply,←mul_assoc]
  exact mul (Submodule.mul_mem_mul (incl p hp) hq)

theorem transfer (fw : FiniteDimensional K W) (fv : FiniteDimensional K V)
    (uw : U ≤ W) (small : U ≤ low K a) (gn : g ≠ 0) (height : a ≤ g.natDegree)
    (le : h ≤ r) (incl : ∀ p ∈ V, g*p ∈ shift W h ⊔ low K h) :
    score U r + (1-(h:ℝ)/(r+1)) * score V r - h ≤ score W r := by
  let L := (shift V (r-h)).map (LinearMap.mulLeft K g)
  let Z := low K (a+r)
  have f₁ := shifted fv (r-h)
  have f₂ := shifted fw r
  have f₃ : FiniteDimensional K Z := (low_bound K (a+r)).finite
  have inc : shift U r ≤ shift W r ⊓ Z :=
    le_inf (multiply_left uw) ((multiply_left small).trans (low_product ..))
  have hi := Submodule.finrank_mono inc
  have ho : finrank K ↥(L ⊓ Z) ≤ r+1 := overlap gn height _
  have hr := rank_difference L (shift W r) Z inferInstance f₂ f₃ (multiply_response le incl a)
  rw [show finrank K L = width V (r-h) from rank_image _ gn] at hr
  have raw : width U r + width V (r-h) ≤ width W r + (r+1) := by
    unfold width at *
    omega
  have cast : (width U r:ℝ) + width V (r-h) ≤ width W r + ((r:ℝ)+1) := by exact_mod_cast raw
  have avg := score_average fv h le
  unfold score at avg ⊢
  rw [Nat.cast_sub le] at avg
  linarith only [avg,cast]

end
end MultiplicationBudget.ShiftProfiles
