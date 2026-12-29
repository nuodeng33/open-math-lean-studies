module

public import LogRank.PairBlockBound

/-! Apply the dual data to the factorization and then make a different orthogonal projection on each output block. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PairBlock

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real Moment JointPick PairLaw PairBand PairMoment
variable {a b c p δ ε t α β μ : ℝ}

variable [Fintype X] [Fintype Y] [Fintype Z] [Fintype I] [Fintype J]

variable {D : Matrix X I ℝ}

def combine (D : Matrix X I ℝ) (p : Matrix X Z ℝ) : Matrix I Z ℝ :=
  Matrix.of fun j k => mean fun x => D x j * p x k

omit [Fintype Z] in
theorem col (D : Matrix X I ℝ) (p : Matrix X Z ℝ) (j : Z) (v : I → ℝ) :
    v ⬝ᵥ (combine D p).col j = mean (fun i => (v ⬝ᵥ D i)*p i j) := by
  simp only [dotProduct,combine,col_apply,of_apply,← times,Finset.sum_mul,← sum_out]
  exact eq_of fun i => sum_congr rfl fun _ _ => by ring

omit [Fintype Z] in
theorem column (h : Flat D t) (ht : 0 ≤ t) (p : Matrix X Z ℝ) (j : Z) :
    ((combine D p).col j) ⬝ᵥ ((combine D p).col j) ≤ t * mean (fun i => (p i j)^2) := by
  let v := (combine D p).col j
  have hv := (cs_avg (fun i => v ⬝ᵥ D i) (fun i => p i j)).trans
    (mul_le_mul_of_nonneg_right (h v) (nn_of fun _ => sq_nonneg _))
  rw [← col] at hv
  rcases (nn v).eq_or_lt with he|he
  · exact he.ge.trans (mul_nonneg ht (nn_of fun _ => sq_nonneg _))
  change (v ⬝ᵥ v)^2 ≤ _ at hv
  change v ⬝ᵥ v ≤ _
  apply le_of_mul_le_mul_left _ he
  linarith only [hv]

theorem total (h : Flat D t) (ht : 0 ≤ t) (p : Matrix X Z ℝ) :
    mass (combine D p) ≤ t * mean (fun i => p i ⬝ᵥ p i) := by
  rw [← mass_trans,mass_sum]
  simp only [dotProduct,← pow_two,sum_out,Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  simpa only [dotProduct,← pow_two,transpose_apply,col_apply] using (column h ht p j)

def pack (Q : Matrix I I ℝ) (D : Matrix X I ℝ) (p : Matrix X Z ℝ) :=
  Q * combine D p

theorem pack_cost [Nonempty X] {Q : Matrix I I ℝ} {p : Matrix X Z ℝ}
    (h : Flat D (2/a)) (ha : 0 < a) (hq : Ortho Q) (hp : ∀ i, p i ⬝ᵥ p i ≤ c) :
    a * mass (pack Q D p) ≤ 2*c := by
  have hv : mass (Q*combine D p) ≤ mass (combine D p) := by
    rw [← mass_trans,transpose_mul,← mass_trans (combine D p),hq.symm]
    exact mass_drop _ (by rw [hq.symm,hq.sq,hq.sq])
  have hu := (hv.trans (total h (by positivity) _)).trans
    (mul_le_mul_of_nonneg_left (PairLaw.cap hp) (by positivity))
  rw [div_mul_eq_mul_div,le_div_iff₀ ha,mul_comm _ a] at hu
  exact hu

end LogRank.PairBlock
