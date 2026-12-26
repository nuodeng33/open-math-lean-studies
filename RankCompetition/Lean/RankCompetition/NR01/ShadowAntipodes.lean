module

public import RankCompetition.NR01.ShadowDimension

/-!
# Antipodal column sums and the support of a side
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Cubic

open Gon

variable {n : ℕ}

open Slice

namespace Joint

variable {r d : ℕ} [NeZero n] (F : Joint n r d) {i j a b x y : Fin n} {s t : Fin r}

variable {p q : Fin r} {c e z w : Fin n}

omit [NeZero n] in
theorem antipodal_sum (ho : root c + root z = 0) (a : Fin n) :
    half n * ((slack n a c + slack n a z : ℝ) : ℂ) = 1 + spin n := by
  have h := precise a c
  have h' := precise a z
  have eq : root z = -root c := by linear_combination ho
  rw [eq] at h'
  rw [Complex.ofReal_add]
  apply mul_left_cancel₀ (mul_ne_zero (nz a) (nz c))
  linear_combination (1/2:ℂ) * h' - (1/2:ℂ) * h

omit [NeZero n] in
theorem anti_weight (ho : root c + root z = 0) (ho' : root i + root w = 0)
    (a : Fin n) :
    ∑ k, F.U a k * ((F.H c k + F.H z k) - (F.H i k + F.H w k)) = 0 := by
  simp only [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,F.prod]
  apply sub_eq_zero.mpr
  apply Complex.ofReal_injective
  exact mul_left_cancel₀ (show half n ≠ 0 from Complex.exp_ne_zero _)
    ((antipodal_sum ho a).trans (antipodal_sum ho' a).symm)

omit [NeZero n] in
theorem vanish_last {v : Fin r → ℝ} (hv : ∀ a, ∑ k, F.U a k * v k = 0)
    (hp : p ∈ F.B a) (h : ∀ s ∈ F.B a, s ≠ p → v s = 0) : v p = 0 := by
  have he := hv a
  rw [sum_eq_single_of_mem p (mem_univ _)] at he
  · exact (mul_eq_zero.mp he).resolve_left (F.mem_B.mp hp)
  intro s _ hn
  by_cases hs : s ∈ F.B a
  · rw [h _ hs hn,mul_zero]
  exact mul_eq_zero_of_left (not_not.mp (mt F.mem_B.mpr hs)) _

omit [NeZero n] in
theorem anti_conflict (ho : root c + root z = 0) (ho' : root i + root w = 0)
    (hp : p ∈ F.B e) (he : F.B e ⊆ insert p (F.B a)) (ht : t ∈ F.B a)
    (hzero : ∀ s ∈ F.B a, s ≠ t → s ∈ F.A c ∧ s ∈ F.A z ∧ s ∈ F.A i ∧ s ∈ F.A w)
    (hc : p ∈ F.A c) (hz : p ∈ F.A z) (hi : p ∉ F.A i) : False := by
  let v (k : Fin r) := (F.H c k + F.H z k) - (F.H i k + F.H w k)
  have hv (b : Fin n) : ∑ k, F.U b k * v k = 0 := F.anti_weight ho ho' b
  have hall : ∀ s ∈ F.B a, s ≠ t → v s = 0 := by
    intro s hs hn
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hzero s hs hn
    simp [v,mem_active.mp h₁,mem_active.mp h₂,mem_active.mp h₃,mem_active.mp h₄]
  have ht' := F.vanish_last hv ht hall
  have hp' : v p = 0 := by
    apply F.vanish_last hv hp
    intro s hs hn
    by_cases e' : s = t
    · exact e'.symm ▸ ht'
    exact hall s ((mem_insert.mp (he hs)).resolve_left hn) e'
  unfold v at hp'
  rw [mem_active.mp hc,mem_active.mp hz] at hp'
  have h' : 0 < F.H i p := (F.nonneg _ _).lt_of_ne (fun e => hi (mem_active.mpr e.symm))
  linarith [F.nonneg w p]

end Joint

end RankCompetition.NR01.Odd.Cubic
