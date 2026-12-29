module

public import LogRank.TraceCoverPolynomial
public import LogRank.TraceCoverAffine

/-! The full values and all the witnesses stay intact while a smaller matrix bounds the size of a recoverable message. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.TraceCover

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q n r k h d m u l g a : ℕ}
open Angle Real
variable [Fintype X] [Fintype Y] [Fintype Z]
variable {t b c : ℝ} {f : X → Y → Bool} {z : X → Z → ℝ}

def weighted (p : X → ℝ) (w : Z → ℕ) (z : X → Z → ℝ) (t : ℝ) (d : ℕ) :=
  (vecMulVec (damp p z t) (damp p z t)).hadamard (partialSum w z t d d)

variable {w : Z → ℕ} {p : X → ℝ}

theorem below (p : X → ℝ) (w : Z → ℕ) (z : X → Z → ℝ) (ht : 0 ≤ t) (d : ℕ) :
    (squareAt p (kernel t z) - weighted p w z t d).PosSemidef := by
  have hh := (outer (damp p z t)).hadamard (subexp w z ht d)
  convert hh using 1
  ext i j
  simp only [Matrix.sub_apply,weighted,damp,hadamard_apply,vecMulVec_apply,base_entry,
    Matrix.map_apply,squareAt,kernel,Matrix.of_apply,g_split]
  ring

omit [Fintype X] in
theorem entry (hp : ∀ i, 0 ≤ p i) (w : Z → ℕ) (z : X → Z → ℝ)
    (t : ℝ) (d : ℕ) (i : X) :
    weighted p w z t d i i =
      p i * (partialSum w z t d d i i / exp (t*(z i ⬝ᵥ z i))) := by
  rw [weighted,hadamard_apply,vecMulVec_apply]
  unfold damp
  rw [← sq,mul_pow,sq_sqrt (hp i),sq,← Real.exp_add,
    show -t/2 * (z i ⬝ᵥ z i) + -t/2 * (z i ⬝ᵥ z i) = -(t*(z i ⬝ᵥ z i)) by ring,
    Real.exp_neg]
  ring

theorem Kraft.trace (hw : Kraft w) (hp : Paths.Mass p)
    (z : X → Z → ℝ) (ht : 0 ≤ t) (d : ℕ) :
    d * (1 - (weighted p w z t d).trace) ≤ t * ∑ i, p i * energy w (z i) := by
  rw [← hp.2,Matrix.trace,← sum_sub_distrib,Finset.mul_sum,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [diag_apply,entry hp.1]
  have he := (div_le_iff₀ (Real.exp_pos _)).mpr (hw.tail z ht d i)
  convert mul_le_mul_of_nonneg_left he (hp.1 i) using 1
  · field_simp
  · ring

theorem Kraft.small [Nonempty X] (hw : Kraft w) (ht : 0 ≤ t) (hd : 0 < d)
    (hg : d*2^d ≤ k)
    (hb : 8*t * (∑ x, fair X x * energy w (z x)) ≤ d) :
    Small t z k := by
  refine ⟨_,below (fair X) w z ht d,(weighted_rank _ _).trans ((hw.rank z t d d).trans hg),?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < (d:ℝ) by exact_mod_cast hd)
  linarith only [hw.trace (fair_law X) z ht d,hb]

end LogRank.TraceCover
