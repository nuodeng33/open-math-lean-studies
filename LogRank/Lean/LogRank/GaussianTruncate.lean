module

public import LogRank.ExponentialRank

/-! Weighted finite covariance under any probability law. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Angle

open Finset Matrix
variable {I J X Y Z : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
  {A B C D H G P Q R S T U V : Matrix I I ℝ} {M : Matrix I J ℝ}

open Real
variable {a b t : ℝ} {z : X → Z → ℝ} {p : X → ℝ}


def damp (p : X → ℝ) (z : X → Z → ℝ) (t : ℝ) :=
  fun i => √(p i) * exp (-t/2 * (z i ⬝ᵥ z i))

def projectorGram (p : X → ℝ) (z : X → Z → ℝ) (t : ℝ) (d : ℕ) :=
  (vecMulVec (damp p z t) (damp p z t)).hadamard (truncForm d (base t z))

theorem projector_rank (p : X → ℝ) (z : X → Z → ℝ) (t : ℝ) (d : ℕ) :
    (projectorGram p z t d).rank ≤ (Fintype.card Z+1)^d :=
  (weighted_rank _ _).trans (rank_trunc _ _ _)

theorem projector_lower (p : X → ℝ) (z : X → Z → ℝ) (ht : 0 ≤ t) (d : ℕ) :
    (squareAt p (kernel t z)-projectorGram p z t d).PosSemidef := by
  have hh := (outer (damp p z t)).hadamard (trunc_diff (base_psd ht z) d)
  convert hh using 1
  ext i j
  simp only [Matrix.sub_apply,projectorGram,damp,hadamard_apply,vecMulVec_apply,base_entry,
    Matrix.map_apply,squareAt,kernel,Matrix.of_apply,g_split]
  ring

omit [Fintype X] in
theorem projector_diag (hp : ∀ i, 0 ≤ p i) (z : X → Z → ℝ) (t : ℝ) (d : ℕ) (i) :
    projectorGram p z t d i i =
    p i * (truncExp d (t*(z i ⬝ᵥ z i))/exp (t*(z i ⬝ᵥ z i))) := by
  rw [projectorGram,hadamard_apply,vecMulVec_apply,trunc_entry,base_entry]
  unfold damp
  rw [← sq,mul_pow,sq_sqrt (hp i),sq,← Real.exp_add,
    show -t/2 * (z i ⬝ᵥ z i) + -t/2 * (z i ⬝ᵥ z i) = -(t*(z i ⬝ᵥ z i)) by ring,
    Real.exp_neg]
  ring

theorem projector_tail (hp : Paths.Mass p) (z : X → Z → ℝ) (ht : 0 ≤ t) (d : ℕ) :
    d * (1 - (projectorGram p z t d).trace) ≤ t * ∑ i, p i * (z i ⬝ᵥ z i) := by
  rw [← hp.2,Matrix.trace,← sum_sub_distrib,Finset.mul_sum,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [diag_apply,projector_diag hp.1]
  have hh := trunc_tail (mul_nonneg ht (nn (z i))) d
  have hu := (div_le_iff₀ (Real.exp_pos _)).mpr hh
  have hm := mul_le_mul_of_nonneg_left hu (hp.1 i)
  convert hm using 1
  · field_simp
  · ring

theorem Bridge.estimate {L : Matrix X X ℝ} (h : Bridge p t z L) (hp : Paths.Mass p)
    (ht : 0 ≤ t) (hb : 0 ≤ b) (hp' : ∀ i, p i ≤ b) (d : ℕ) (hd : 0 < d)
    (hy : 8*t * (∑ i, p i * (z i ⬝ᵥ z i)) ≤ d) :
    success L ≤ 2*b*((Fintype.card Z+1:ℝ)^d)+1/4 := by
  let M := projectorGram p z t d
  have hm := h.compression hp hb hp' (projector_lower p z ht d)
  have hl : 2*(1-M.trace) ≤ 1/4 := by
    apply le_of_mul_le_mul_left _ (show 0 < (d:ℝ) by exact_mod_cast hd)
    unfold M
    linarith only [projector_tail hp z ht d,hy]
  have hr : (M.rank:ℝ) ≤ (Fintype.card Z+1:ℝ)^d := by
    exact_mod_cast projector_rank p z t d
  rw [mul_assoc]
  exact hm.trans (add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hr hb) (by norm_num)) hl)

end LogRank.Angle
