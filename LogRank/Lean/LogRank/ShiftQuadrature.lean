module

public import LogRank.ShiftGrid
public import LogRank.ShiftSeparate

/-! A common subword test for a real subspace. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Translates

open Finset Matrix Module LogRankConjecture
open scoped Classical
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I] {k h d : ℕ}


variable {T : I → Y → Y} {U : Angle.Functions Y}

theorem zero_sum (F : Angle.Frame (zeroSpace U)) : ∑ y, F.op.col y = 0 := by
  funext z
  have hs := (zeroSpace_iff.mp (F.member z)).2
  have he (y : Y) : F.op.col y z = F.op.col z y :=
    congrArg (fun M : Matrix Y Y ℝ => M y z) F.trans
  simp only [Finset.sum_apply,he,Pi.zero_apply]
  exact hs

theorem energy_zero (F : Angle.Frame (zeroSpace U)) :
    mass F.op.col ≤ (finrank ℝ U:ℝ) := by
  simp only [mass,F.len,F.sum]
  exact_mod_cast (Submodule.finrank_mono (inf_le_left : zeroSpace U ≤ U))

/-- A single grid tests every vector in the centered space, with a
dimension cost independent of the number of possible tests. -/
theorem quadrature [Nonempty I] [Nonempty Y] (ht : Uniform T)
    (hb : ∀ i, Function.Bijective (T i)) (k : ℕ) (U : Angle.Functions Y) :
    ∃ (L : List I) (y : Y), L.length = k ∧
      ∀ v ∈ zeroSpace U, ∀ c : ℝ, (∀ z ∈ grid T L y, v z = c) →
        2^k * Fintype.card Y * c^2 ≤ (finrank ℝ U:ℝ) * (v ⬝ᵥ v) := by
  obtain ⟨F⟩ := Angle.frameOfSpace (zeroSpace U)
  obtain ⟨L,y,u,hl,hu,hg⟩ := small_grid ht hb k (zero_sum F)
  refine ⟨L,y,hl,?_⟩
  intro v hv c he
  have hcv := hg v c (fun z hz => (columns F hv z).trans (he z hz))
  have hs := Angle.cs u v
  rw [hcv] at hs
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^k)
  calc
    _ = (Fintype.card Y:ℝ) * (2^k * c)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity : (0:ℝ) ≤ Fintype.card Y)
    _ = (Fintype.card Y:ℝ) * (u ⬝ᵥ u) * (v ⬝ᵥ v) := (mul_assoc _ _ _).symm
    _ ≤ 2^k * (finrank ℝ U:ℝ) * (v ⬝ᵥ v) := mul_le_mul_of_nonneg_right
      (hu.trans (mul_le_mul_of_nonneg_left (energy_zero F) (by positivity))) (Angle.nn _)
    _ = _ := mul_assoc _ _ _

end LogRank.Translates
