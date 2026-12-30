module

public import LogRank.RigidPricePairs

/-! Squaring a true sign column eliminates all mixed terms.
A single nonzero coefficient remains. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Layers

open Finset Matrix Module

variable {X Y : Type} {s : ℕ} {f : X → Y → Bool}

private theorem sign_prod (f : X → Y → Bool) (y : Y) :
    (Paths.signed f).col y * (Paths.signed f).col y = 1 := by
  ext x
  exact (sq (Paths.signed f x y)).symm.trans (Angle.sign_square f x y)

variable [Fintype X]

private theorem pair_zero (c : Fin s → Y)
    (hc : Submodule.span ℝ (Set.range ((Paths.signed f).col ∘ c)) =
      Submodule.span ℝ (Set.range (Paths.signed f).col))
    (h₂ : 1 + s.choose 2 ≤ finrank ℝ (Halo.degree f 2))
    (y : Y) (a : Fin s → ℝ) (ha : ∑ i, a i • (Paths.signed f).col (c i) =
      (Paths.signed f).col y) (i j : Fin s) (h : i ≠ j) : a i * a j = 0 := by
  obtain ⟨z,hz,ht⟩ := pair_dual c hc h₂ h
  have he : ((Paths.signed f).col y * (Paths.signed f).col y) ⬝ᵥ z = 0 := by
    rw [sign_prod,hz]
  rw [← ha,Finset.sum_mul] at he
  simp only [Finset.mul_sum,smul_mul_assoc,mul_smul_comm,sum_dotProduct,smul_dotProduct,
    smul_eq_mul,ht,mul_add,sum_add_distrib,mul_ite,mul_zero,mul_one,
    ← ite_sum_zero,sum_ite_eq',mem_univ,ite_true] at he
  linarith only [he]

theorem signed_choice [Nonempty X] (c : Fin s → Y)
    (hc : Submodule.span ℝ (Set.range ((Paths.signed f).col ∘ c)) =
      Submodule.span ℝ (Set.range (Paths.signed f).col))
    (h₂ : 1 + s.choose 2 ≤ finrank ℝ (Halo.degree f 2)) (y : Y) :
    ∃ i, (Paths.signed f).col y = (Paths.signed f).col (c i) ∨
      (Paths.signed f).col y = -(Paths.signed f).col (c i) := by
  have hy : (Paths.signed f).col y ∈
      Submodule.span ℝ (Set.range ((Paths.signed f).col ∘ c)) := by
    rw [hc]
    exact Submodule.subset_span (Set.mem_range_self _)
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hy
  simp only [Function.comp_apply] at ha
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨i,hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra! h
    simp only [h,zero_smul,sum_const_zero] at ha
    have hh := congrFun ha x
    simp [Paths.signed] at hh
    split at hh <;> norm_num at hh
  have hm : a i • (Paths.signed f).col (c i) = (Paths.signed f).col y := by
    rw [← ha,sum_eq_single i]
    · intro j _ hji
      rw [(mul_eq_zero.mp (pair_zero c hc h₂ y a ha i j (Ne.symm hji))).resolve_left hi,
        zero_smul]
    simp
  have hsq := congrArg (fun v : X → ℝ => (v x)^2) hm
  change (a i * Paths.signed f x (c i))^2 = (Paths.signed f x y)^2 at hsq
  rw [mul_pow,Angle.sign_square,Angle.sign_square,mul_one] at hsq
  refine ⟨i,?_⟩
  rcases sq_eq_one_iff.mp hsq with hv|hv
  · left
    rw [← hm,hv,one_smul]
  right
  rw [← hm,hv,neg_one_smul]

end LogRank.Layers
