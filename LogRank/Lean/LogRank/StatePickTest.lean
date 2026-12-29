module

public import LogRank.StatePickStability

/-! A single chosen set works for every subsequent real test, with arbitrary output dimension. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.StatePick

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real BinaryGrowth
variable {t c e : ℝ} [Fintype X] [Fintype Y] [Fintype Z]

variable {z : Matrix X Z ℝ} {S T : Finset X}

def cloud (z : Matrix X Z ℝ) (S : Finset X) : Matrix ↥S Z ℝ :=
  (√(S.card:ℝ))⁻¹ • rows z S

omit [Fintype X] [Fintype Z] in
theorem cloud_gram (z : Matrix X Z ℝ) (S : Finset X) :
    (cloud z S)ᵀ * cloud z S = avg z S := by
  rw [cloud,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,← sq,
    inv_pow,sq_sqrt (by positivity)]
  rfl

variable [Fintype I] {U : Finset X}

omit [Fintype X] in
theorem read (H : Matrix I Z ℝ) (z : Matrix X Z ℝ) (S : Finset X) :
    nuclear (H*(cloud z S)ᵀ) = nuclear (H*(view z S).rt) := by
  apply nuclear_gram
  rw [transpose_mul,transpose_transpose,transpose_mul,(view z S).rt_symm,
    Matrix.mul_assoc,← Matrix.mul_assoc (cloud z S)ᵀ,cloud_gram,
    Matrix.mul_assoc H,← Matrix.mul_assoc (view z S).rt,(view z S).rt_sq]

omit [Fintype X] in
theorem Chosen.bound (h : Chosen z (64*(1+n)*t) T) (ht : 0 < t)
    (hs : S ⊆ T) (hn : S.Nonempty) (he : T.card ≤ 2^n * S.card) :
    t * mass ((view z S).rt - (view z T).rt) ≤ 1/64 := by
  have hx := h.stable (by positivity) hs hn
  have ht' := log_scale (hn.mono hs).card_pos hn.card_pos he
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 64*(1+(n:ℝ)))
  linarith only [hx,ht']

omit [Fintype X] in
theorem Chosen.compare (h : Chosen z (64*(1+n)*t) T) (ht : 0 < t)
    (hs : S ⊆ T) (hn : S.Nonempty) (he : T.card ≤ 2^n * S.card)
    (hu : U ⊆ T) (hm : U.Nonempty) (hg : T.card ≤ 2^n * U.card)
    (H : Matrix I Z ℝ) (hh : mass H ≤ t) :
    nuclear (H*(cloud z S)ᵀ) ≤ nuclear (H*(cloud z U)ᵀ) + 1/4 := by
  rw [read,read]
  let W := (view z S).rt - (view z U).rt
  have hw := near (view z S).rt (view z U).rt (view z T).rt
  have hc : nuclear (H*W) ≤ 1/4 := by
    apply le_of_sq_le_sq _ (by norm_num)
    apply ((nuclear_charge _ _).trans
      (mul_le_mul_of_nonneg_right hh (mass_nn _))).trans
    unfold W
    linarith only [mul_le_mul_of_nonneg_left hw ht.le,h.bound ht hs hn he,h.bound ht hu hm hg]
  have hj := (nuclear_add (H*(view z U).rt) (H*W)).trans (add_le_add le_rfl hc)
  rwa [← Matrix.mul_add,show (view z U).rt+W=(view z S).rt by unfold W; abel] at hj

end LogRank.StatePick
