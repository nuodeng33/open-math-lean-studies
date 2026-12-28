module

public import AScalar.Penalty

/-! MEAN-PAIR. The full scalar distance formula (5), with arbitrary centered monic data subject only to the stated guards. -/
@[expose] public section
namespace MultiplicationBudget.AScalar
open Polynomial ABCCommon MeanPair
noncomputable section

variable {H D M Q S f g w p q F G r : ℝ[X]} {a b c d e z μ κ α t : ℝ}
  {U V W Y : Space ℝ} {m n : ℕ}


open Metric Set

def score (y : Coeff 32) (z : Candidate) :=
  dist y (coeffs 32 z.image) + z.penalty

theorem distance_le (y : Coeff 32) (z : Candidate) : infDist y KA ≤ score y z := by
  have h : coeffs 32 z.realization ∈ outputs := ⟨_,z.path,rfl⟩
  exact (infDist_le_dist_of_mem (show coeffs 32 z.realization ∈ KA from subset_closure h)).trans
    ((dist_triangle _ (coeffs 32 z.image) _).trans (add_le_add le_rfl z.bound))

theorem greatest_lower (y : Coeff 32) : IsGLB (Set.range (score y)) (infDist y KA) := by
  constructor
  · rintro _ ⟨z,rfl⟩
    exact distance_le y z
  intro d hd
  rw [←zero_penalty_dense,infDist_closure]
  apply (le_infDist exact_nonempty).mpr
  rintro _ ⟨z,hz,rfl⟩
  have h := hd (mem_range_self z)
  simpa only [score,Candidate.penalty,hz,abs_zero,mul_zero,zero_mul,add_zero] using h

/-- MEAN-PAIR (5), for every real coefficient vector in degrees zero through thirty-two. -/
theorem distance_formula (y : Coeff 32) :
    infDist y KA = ⨅ z : Candidate, dist y (coeffs 32 z.image) +
      ‖transform z.scale z.shift‖ * |resR z.mean z.diff| *
      (2*‖coeffs 16 z.mean‖ + |resR z.mean z.diff|) := by
  exact (greatest_lower y).sInf_eq.symm

end
end MultiplicationBudget.AScalar
