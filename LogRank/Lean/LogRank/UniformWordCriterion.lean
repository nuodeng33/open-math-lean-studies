module

public import LogRank.PublicPrice

/-! A test of the average score over all entries. Only the
overall mass enters this estimate. The row and column sums
can vary freely. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Saddle

open Finset Real
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    {a b u v : ℝ} {w s t : I → ℝ} {F : Matrix X Y ℝ} {r n k h : ℕ}

open Paths
variable {d m : ℕ} {T : Potential X Y}

open LogRank.Positive PolygonXC

variable {P : Bits d → X → ℝ} {Q : Bits d → Y → ℝ}

variable {G : Matrix (Bits (m^2)) (Bits (m^2)) ℝ}

variable {L : Matrix (Bits d) (Bits d) ℝ}

def densityOf (L : Matrix (Bits d) (Bits d) ℝ) :=
  avg (fair _) fun x => avg (fair _) (L x)

theorem score_bound {T : Potential (Bits d) (Bits d)}
    (ht : Relative L n T) (hl : ∀ x y, 0 ≤ L x y) :
    test L ≤ 4*densityOf L*(log n-log (densityOf L)) := by
  have h₁ (x) := (ht.bound _ _ (point_mass x) (mass_mix (fair_mass _) point_mass))
  have h₂ (y) := (ht.bound _ _ (mass_mix (fair_mass _) point_mass) (point_mass y))
  simp only [mix_right,mix_left,pair_point] at h₁ h₂
  have hu := ((abs_avg (fair_mass _) _).trans (avg_mono (fair_mass _) h₁)).trans
    (avg_tangent (fair_mass _) (fun x => avg_nn (fair_mass _) (hl x)))
  have hv := ((abs_avg (fair_mass _) _).trans (avg_mono (fair_mass _) h₂)).trans
    (avg_tangent (fair_mass _) (fun y => avg_nn (fair_mass _) (fun x => hl x y)))
  rw [avg_swap (fair _) (fair _) (fun y x => L x y)] at hv
  have hh := (assess_le ht point_mass point_mass).trans
    (sub_le_sub (abs_le.mp hu).2 (abs_le.mp hv).1)
  simp only [assess,pair_point] at hh
  exact hh.trans_eq (by unfold densityOf; ring)

theorem cheap_words {f : Bits d → Bits d → Bool} (hh : Computes f h) :
    test (bitMatrix f) ≤ 4*densityOf (bitMatrix f)*(h-log (densityOf (bitMatrix f))) := by
  obtain ⟨_,ht⟩ := relative (below f true) (hh.width true)
  have hv := score_bound ht (bit_nn f)
  have hn : 0 ≤ densityOf (bitMatrix f) :=
    avg_nn (fair_mass _) fun x => avg_nn (fair_mass _) (bit_nn f x)
  rw [colorMatrix_true] at hv
  apply hv.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  gcongr
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  exact mul_le_of_le_one_right (by positivity) log_two_small

theorem word_criterion (hc : Claim) :
    ∃ A p : ℕ, ∀ (d : ℕ) (f : Bits d → Bits d → Bool),
      let F := bitMatrix f
      test F ≤ 4*densityOf F*((↑(A*height F.rank^p:ℕ):ℝ)-log (densityOf F)) := by
  obtain ⟨A,p,he⟩ := claim_iff_polyCost.mp hc
  exact ⟨A,p,fun d f => cheap_words (he _ _ f)⟩

end LogRank.Saddle
