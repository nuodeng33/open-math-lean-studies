module

public import LogRank.CenteredWitness

/-! Ordered monomial coefficients are sufficient. No assumption
about exact interpolation away from the opposite support. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Angle

open Finset Matrix
variable {I J X Y Z : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
  {A B C D H G P Q R S T U V : Matrix I I ℝ} {M : Matrix I J ℝ}

open Real
variable {a b t : ℝ} {z : X → Z → ℝ} {p : X → ℝ}


abbrev words (Z : Type) (d : ℕ) := Σ k : Fin d, Fin k.val → Z

def features (z : X → Z → ℝ) (t : ℝ) (x : X) (d : ℕ) : Matrix X (words Z d) ℝ :=
  Matrix.of fun i w =>
    √(t^w.1.val / w.1.val.factorial) * ∏ j, (z i (w.2 j) - z x (w.2 j))

omit [Fintype X] in
theorem features_prod (ht : 0 ≤ t) (z : X → Z → ℝ) (x) (d) :
    features z t x d * (features z t x d)ᵀ = truncForm d (centered t z x) := by
  ext i j
  rw [Matrix.mul_apply,trunc_entry,truncExp,← Fin.sum_univ_eq_sum_range]
  change (∑ w : (Σ k : Fin d, Fin k.val → Z), _) = _
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun k _ => ?_
  rw [show centered t z x i j =
    t * ∑ r, (z i r - z x r)*(z j r-z x r) from rfl,mul_pow,Fintype.sum_pow,Finset.mul_sum,
    Finset.sum_div]
  apply sum_congr rfl
  intro w _
  simp only [features,Matrix.of_apply,transpose_apply,Finset.prod_mul_distrib]
  rw [mul_mul_mul_comm,Real.mul_self_sqrt (by positivity)]
  ring

theorem words_separate {s : X → ℝ} {x : X} {c : ℝ} {d : ℕ}
    (v : words Z d → ℝ) (ht : 0 ≤ t) (hc : 0 < c)
    (hv : 4*c*(v ⬝ᵥ v - 1) ≤ 1)
    (hx : (features z t x d *ᵥ v) x = 1)
    (hs : ∀ i, s i ≠ s x → (features z t x d *ᵥ v) i = 0) :
    Separates (kernel t z) x s c := by
  apply Germ.separates _ ht hc
  apply Germ.of_features v hc.le hv _ hx hs
  rw [features_prod ht]
  exact trunc_diff (centered_pos ht z x) d

end LogRank.Angle
