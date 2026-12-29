module

public import LogRank.PairLawOverlap

/-! Relate the empirical tests to a single moment matrix, also on subsets and in singular directions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PairBand

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real Moment JointPick PairLaw BinaryGrowth
variable {a b c p δ ε t α β μ : ℝ}

variable [Fintype Z] {P Q M : Matrix Z Z ℝ} {z : Matrix X Z ℝ}

def quad (M : Matrix Z Z ℝ) (v : Z → ℝ) := v ⬝ᵥ M *ᵥ v

def limit (M : Matrix Z Z ℝ) (a : ℝ) : Prop := ∀ v, quad M v ≤ a*(v ⬝ᵥ v)

omit [Fintype Z] in
theorem kernel (z : Matrix X Z ℝ) (S : Finset X) :
    StatePick.avg z S = covariance (fun i => z i) S := by
  ext i j
  rw [StatePick.avg,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,covariance,of_apply,
    Moment.avg,← Finset.sum_attach S,inv_mul_eq_div]
  rfl

theorem trace_data (z : Matrix X Z ℝ) (S : Finset X) (M : Matrix Z Z ℝ) :
    Moment.avg S (fun i => quad M (z i)) = (M * StatePick.avg z S).trace := by
  exact (JointPick.dot_trace z M S).symm.trans (by
    rw [(StatePick.view z S).rt_symm,Matrix.mul_assoc,(StatePick.view z S).rt_sq])

theorem ray (z : Matrix X Z ℝ) (S : Finset X) (v : Z → ℝ) :
    quad (StatePick.avg z S) v = Moment.avg S (fun i => (v ⬝ᵥ z i)^2) := by
  rw [quad,kernel,covariance_test]

theorem limit.op (h : limit M a) (hm : M.PosSemidef) : opLE M a := by
  intro v
  let w := M *ᵥ v
  have h₀ := (posSemidef_iff_dotProduct_mulVec.mp hm).2
  have hn (u : Z → ℝ) : 0 ≤ quad M u := by simpa only [quad,star_trivial] using h₀ u
  obtain ⟨A,ha,he⟩ := root_exists hm
  have eq (u v : Z → ℝ) : (A *ᵥ u) ⬝ᵥ A *ᵥ v = u ⬝ᵥ M *ᵥ v := by
    rw [dotProduct_mulVec,← mulVec_transpose,sym ha,mulVec_mulVec,he,dotProduct_comm]
    rw [dotProduct_mulVec v,← mulVec_transpose,sym hm,dotProduct_comm]
  have hh := cs (A *ᵥ w) (A *ᵥ v)
  rw [eq,eq,eq] at hh
  have hv : (w ⬝ᵥ w)^2 ≤ a*(w ⬝ᵥ w) * (a*(v ⬝ᵥ v)) :=
    hh.trans (mul_le_mul (h w) (h v) (hn v) ((hn w).trans (h w)))
  change w ⬝ᵥ w ≤ _
  rcases (nn w).eq_or_lt with hu|hu
  · exact hu.ge.trans (mul_nonneg (sq_nonneg _) (nn _))
  apply le_of_mul_le_mul_left _ hu
  linarith only [hv]

end LogRank.PairBand
