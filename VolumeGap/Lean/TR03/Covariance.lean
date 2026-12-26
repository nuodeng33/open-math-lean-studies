module

public import TR03.Observation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Reduction to the balanced real problem at the observation size.
This covers the direction complementary to the precision reduction. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03
open Matrix Finset
variable {n t b k : ℕ} {l : Fin n → ℝ} {a : ℝ}

theorem shift_paid (hl : Positive l) (hk : 2 ≤ k)
    (hn : (t+1)*(2*k)+b=n)
    (hM : 6*(k:ℝ)*a ≤ (∑ i ∈ (univ.map (Walsh.topEmbedding (arrange l hn) 0))ᶜ, l i))
    (V : Ortho (Fin n)) (I : Pick (Fin n) k) : 6*(k:ℝ)*a ≤ err (gram l V) I.val := by
  let S := univ.map (Walsh.topEmbedding (arrange l hn) 0)
  have hs : S.card = 2*k := by unfold S; rw [card_map,card_univ,Fintype.card_fin]
  refine hM.trans (tail_le_err hl (S := S) (card_pos.mp (by omega)) (by omega) ?_ V I)
  intro i hi j hj
  obtain ⟨g,_,rfl⟩ := mem_map.mp hj
  exact walsh_top_order l hn hi g

theorem covariance_x (hl : Positive l) (hk : 2 ≤ k) (hn : (t+1)*(2*k)+b=n)
    (ha : 0 ≤ a) {W : Flat (0 : Fin (t+1))} (hw : W.PairFloor (l ∘ arrange l hn) a)
    (hM : 6*(k:ℝ)*a ≤ (∑ i ∈ (univ.map (Walsh.topEmbedding (arrange l hn) 0))ᶜ, l i)) :
    x k (Flat.shifted 0 (l ∘ arrange l hn) a) ≤ (8/3:ℝ) * x k l := by
  let e := arrange l hn
  let p := Flat.shifted 0 (l ∘ e) a
  have hp : Positive p := fun i => add_pos_of_pos_of_nonneg (hl (e (.inl (0,i)))) ha
  have ht : 0 < (Fintype.card (Fin (t+1)) : ℝ) := by rw [Fintype.card_fin]; positivity
  have hu : k ≤ Fintype.card (Fin (2*k)) := by rw [Fintype.card_fin]; omega
  obtain ⟨V,hV⟩ := (le_x_iff hp hu _).mp le_rfl
  obtain ⟨R,hR⟩ := realize_rotation ht (W.scale_orth V) e
  have hr : Rotates W V e R := hR
  have hv : k ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    have hs := Nat.mul_le_mul_right (2*k) (show 1 ≤ t+1 by omega)
    omega
  obtain ⟨I,hI⟩ := (x_le_iff hl hv _).mp le_rfl R
  have hc := label_count (reading e I.val)
  rw [Fintype.card_coe,I.property] at hc
  have hg : gram p V = gram (Flat.topSpec 0 (l ∘ e)) V + a • (1 : Sq (Fin (2*k))) :=
    gram_add _ _ _
  obtain ⟨J,hJ⟩ := (hr.reads hl ha hw I.val).total (gram_pos hl R) (gram_pos hp V)
    hg ha (Fintype.card_fin _).symm (by omega) hc (shift_paid hl hk hn hM R I)
  exact (hV J).trans (hJ.trans (mul_le_mul_of_nonneg_left hI (by norm_num)))

theorem covariance_to_balanced (hl : Positive l) (hk : 2 ≤ k) (hn : 2*k ≤ n) :
    ∃ p : Fin (2*k) → ℝ, Positive p ∧
      y k l / x k l ≤ (260/3:ℝ) * (y k p / x k p) := by
  obtain ⟨t,d,hd,ht,ht'⟩ := choose_dyadic (by omega : 0 < 2*k) hn
  have hu : (t+1)*(2*k)+(n-(t+1)*(2*k)) = n := by omega
  obtain ⟨W,a,ha,hw,hm,he⟩ := walsh_comparison hl hk hu hd (by omega)
  let e := arrange l hu
  let p := Flat.shifted 0 (l ∘ e) a
  have hp : Positive p := fun i => add_pos_of_pos_of_nonneg (hl (e (.inl (0,i)))) ha
  have hx : x k p ≤ (8/3:ℝ)*x k l := covariance_x hl hk hu ha hw hm
  have hy : y k l ≤ (65/2:ℝ)*y k p := by
    unfold y
    rw [mul_left_comm (65/2:ℝ)]
    exact mul_le_mul_of_nonneg_left he (by positivity)
  have ht₁ : k < Fintype.card (Fin n) := by rw [Fintype.card_fin];omega
  have ht₂ : k < Fintype.card (Fin (2*k)) := by rw [Fintype.card_fin];omega
  refine ⟨p,hp,?_⟩
  rw [← mul_div_assoc,div_le_div_iff₀ (x_pos hl ht₁) (x_pos hp ht₂)]
  linarith only [mul_le_mul_of_nonneg_right hy (x_pos hp ht₂).le,
    mul_le_mul_of_nonneg_left hx (y_pos hp ht₂).le]

theorem covariance_reduction (hk : 2 ≤ k) (hn : 2*k ≤ n) :
    R n k ≤ (260/3:ℝ) * R (2*k) k := by
  have hp : Positive (fun _ : Fin n => (1:ℝ)) := fun _ => one_pos
  refine csSup_le ⟨_,_,hp,rfl⟩ ?_
  rintro _ ⟨v,hv,rfl⟩
  obtain ⟨p,hpos,he⟩ := covariance_to_balanced hv hk hn
  exact he.trans (mul_le_mul_of_nonneg_left (ratio_le_R (by omega) hpos) (by norm_num))

end TR03
