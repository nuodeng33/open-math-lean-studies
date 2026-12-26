module

public import RankCompetition.NR01.TransferOddRigidity

/-! Half-angle estimates for a normalized companion entry. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer.Arc

variable {n : ℕ}

def gain (n : ℕ) (x : ℝ) := (cos (theta n) + cos x) / (2*cos (theta n))

lemma gain_eq (n : ℕ) (x : ℝ) :
    gain n x = cos ((x-theta n)/2) * cos ((x+theta n)/2) / cos (theta n) := by
  let a := (x-theta n)/2
  let b := (x+theta n)/2
  have he : cos (theta n) + cos x = 2 * (cos a * cos b) := by
    rw [show cos (theta n) = cos (b-a) by rw [show b-a=theta n by unfold a b;ring],
      show cos x = cos (b+a) by rw [show b+a=x by unfold a b;ring],cos_sub,cos_add]
    ring
  rw [gain,he,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]

lemma gain_le (hn : 3 ≤ n) {x : ℝ} (hx : theta n ≤ x) (hx' : x ≤ π) :
    gain n x ≤ 1 := by
  have hθ := positive_step (n := n) (by omega)
  have he := cos_le_cos_of_nonneg_of_le_pi hθ.le hx' hx
  rw [gain,div_le_one (mul_pos (by norm_num) (Odd.Gon.cos_pos hn))]
  linarith

lemma gain_lower (hn : 3 ≤ n) {x : ℝ} (hx : theta n ≤ x) (hx' : x+theta n < π) :
    0 < cos ((x+theta n)/2)^2 ∧ cos ((x+theta n)/2)^2 ≤ gain n x := by
  have hθ := positive_step (n := n) (by omega)
  have hp : 0 < cos ((x+theta n)/2) := cos_pos_of_mem_Ioo ⟨by linarith,by linarith⟩
  have he : cos ((x+theta n)/2) ≤ cos ((x-theta n)/2) :=
    cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  refine ⟨sq_pos_of_pos hp,?_⟩
  rw [gain_eq,le_div_iff₀ (Odd.Gon.cos_pos hn)]
  exact (mul_le_of_le_one_right (sq_nonneg _) (cos_le_one _)).trans
    (by rw [sq];exact mul_le_mul_of_nonneg_right he hp.le)

lemma gain_upper (hn : 3 ≤ n) {x : ℝ} (hx : theta n < x) (hx' : x ≤ π) :
    gain n x < cos ((x-theta n)/2)^2 := by
  have hθ := positive_step (n := n) (by omega)
  let b := (x-theta n)/2
  have hp : 0 < cos b := cos_pos_of_mem_Ioo ⟨by unfold b;linarith,by unfold b;linarith⟩
  have hs : 0 < sin b := sin_pos_of_pos_of_lt_pi (by unfold b;linarith) (by unfold b;linarith)
  have he : cos (b+theta n) < cos b * cos (theta n) := by
    rw [cos_add]
    exact sub_lt_self _ (mul_pos hs (Odd.Gon.sin_pos hn))
  rw [gain_eq,div_lt_iff₀ (Odd.Gon.cos_pos hn),show (x+theta n)/2=b+theta n by unfold b;ring]
  exact (mul_lt_mul_of_pos_left he hp).trans_eq (by unfold b;ring)

lemma cos_product {I : Type*} (S : Finset I) (f : I → ℝ)
    (hp : ∀ i ∈ S, 0 ≤ f i) (hs : ∑ i ∈ S, f i ≤ π/2) :
    cos (∑ i ∈ S, f i) ≤ ∏ i ∈ S, cos (f i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have h₁ := hp i (mem_insert_self _ _)
    have ht : ∀ j ∈ S, 0 ≤ f j := fun _ hj => hp _ (mem_insert_of_mem hj)
    have h₂ := sum_nonneg ht
    rw [sum_insert hi] at hs ⊢
    rw [prod_insert hi,cos_add]
    have hc : 0 ≤ cos (f i) := cos_nonneg_of_mem_Icc ⟨by linarith,by linarith⟩
    have hv : 0 ≤ sin (f i) := sin_nonneg_of_nonneg_of_le_pi h₁ (by linarith)
    have hw : 0 ≤ sin (∑ j ∈ S, f j) := sin_nonneg_of_nonneg_of_le_pi h₂ (by linarith)
    exact (sub_le_self _ (mul_nonneg hv hw)).trans
      (mul_le_mul_of_nonneg_left (ih ht (by linarith)) hc)

end RankCompetition.NR01.Transfer.Arc
