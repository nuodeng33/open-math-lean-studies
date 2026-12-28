module

public import LogRank.CreditOverlap

/-! A partially successful choice of fits also controls the error.
An anchor with no certificate is assigned credit zero. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Angle

open Finset Matrix
variable {I J X Y Z : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
  {A B C D H G P Q R S T U V : Matrix I I ℝ} {M : Matrix I J ℝ}

open Real
variable {a b t : ℝ} {z : X → Z → ℝ} {p : X → ℝ}


variable {L : Matrix X X ℝ} {s c : X → ℝ}

theorem Bridge.one_side (h : Bridge p t z L) (hp : ∀ x, 0 ≤ p x)
    (hs : ∀ i, s i ^ 2 = 1) (hc : ∀ x, Separates (kernel t z) x s (c x))
    (b : ℝ) (hb : b^2 = 1) :
    errors L s ≤ 2 * ∑ i, if s i = b then 0 else p i/(1+4*c i) := by
  classical
  let D := diagonal (side s b)
  obtain ⟨U,hu,he⟩ := projection (L*D)
  let P := L*D*U
  have hsym : Pᵀ = P := hu
  have hid : P*P = P := by
    change P * (L*D*U) = _
    rw [← Matrix.mul_assoc,show P*(L*D) = L*D from he]
  have hm := symmetric_prediction (D := D) h.1 (diagonal_transpose _) hsym
  rw [show mass (D*L-L*D) = errors L s from side_mass hs hb L] at hm
  apply hm.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [← mass_trans,mass_sum]
  apply sum_le_sum
  intro i _
  have hd (j) : (L*D) j i = L j i * side s b i := mul_diagonal _ _ _ _
  by_cases hi : s i = b
  · have hj (j) : (L*D) j i = L j i := by simp [hd,side,hi]
    have ht (j) : (P*L) j i = L j i := by
      have hh := congrFun (congrFun (show P*(L*D) = L*D from he) j) i
      rw [hj,Matrix.mul_apply] at hh
      simpa only [Matrix.mul_apply,hj] using hh
    simp [transpose_apply,Matrix.sub_apply,ht,hj,hi]
  have hh : P *ᵥ L.col i = L *ᵥ (D *ᵥ (U *ᵥ L.col i)) := by
    rw [mulVec_mulVec,mulVec_mulVec]
  have hv (j) (hji : s j = s i) : (D *ᵥ (U *ᵥ L.col i)) j = 0 := by
    simp [D,mulVec,dotProduct,diagonal_apply,side,hji,hi]
  have ht := h.projected hp (hc i) hsym hid _ hv hh
  have hj (j) : (L*D) j i = 0 := by simp [hd,side,hi]
  simp only [transpose_apply,Matrix.sub_apply,hj,sub_zero,ite_eq_right hi,sq]
  exact ht

theorem Bridge.both_sides (h : Bridge p t z L) (hp : ∀ x, 0 ≤ p x)
    (hs : ∀ i, s i ^ 2 = 1) (hc : ∀ x, Separates (kernel t z) x s (c x)) :
    errors L s ≤ ∑ i, p i/(1+4*c i) := by
  have h₁ := h.one_side hp hs hc 1 (by norm_num)
  have h₂ := h.one_side hp hs hc (-1) (by norm_num)
  have hm := add_le_add h₁ h₂
  rw [← mul_add,← sum_add_distrib] at hm
  have he (i) (a : ℝ) : (if s i = 1 then 0 else a) + (if s i = -1 then 0 else a) = a := by
    have hj : s i = 1 ∨ s i = -1 := by
      have hz : (s i -1)*(s i+1)=0 := by linarith only [hs i]
      exact (mul_eq_zero.mp hz).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left
    rcases hj with hj|hj <;> norm_num [hj]
  simp only [he] at hm
  linarith only [hm]

theorem Bridge.compound (n : ℕ) (h : Bridge p (n*t) z L) (hp : ∀ x, 0 ≤ p x)
    (hs : ∀ i, s i ^ 2 = 1) (hc : ∀ x, Separates (kernel t z) x s (c x)) :
    errors L s ≤ ∑ i, p i/(1+4*c i)^n := by
  have hh := h.both_sides hp hs (fun x => (hc x).times n)
  simpa only [show ∀ w, 1+4 * repeated n w = (1+4*w)^n from
    fun w => by unfold repeated; ring] using hh

end LogRank.Angle
