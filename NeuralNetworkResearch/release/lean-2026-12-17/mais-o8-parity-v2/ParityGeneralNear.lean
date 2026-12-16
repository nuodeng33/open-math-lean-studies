import ParityGeneralEnergy
import ParityGeneralOrigin
/-! # Divergent separator: the probe cannot cross zero after entering the negative side -/
noncomputable section
namespace MAIS.CoinLine.ParityGeneral
open Mixed Finset Filter Real Set
open scoped Topology
open Parity (State a u sep dominated_increment convergence_of_increment sign_persistence)

variable {L : ℕ} {ε : ℝ}


theorem probe_prod (i : Datum L) : 1 ≤ ip (x i) (probe L) ∧ ip (x i) (probe L) ≤ (B L)^2 := by
  have hm : (ceiling L:ℝ) ≤ L := by exact_mod_cast (half_bounds L).1
  have hp : (p i:ℝ) ≤ L := by exact_mod_cast (encoded i).1
  simp only [ip,x,probe_pair,mul_zero,add_zero]
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  · have hx := mul_le_mul hp hm (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    unfold B
    nlinarith only [hx, sq_nonneg (L:ℝ),Nat.cast_nonneg (α:=ℝ) L]

set_option maxHeartbeats 500000 in
theorem near_gate (hL : 8 ≤ L) {S : State} {t : ℝ} (ht : 0 < t) (he : sep (u S) = t)
    (hx : |(u S).1| ≤ (1+1/(8*(ceiling L:ℝ)))*t) (hw : -t/4 ≤ w L S)
    {i : Datum L} (hp : p i < c i) :
    t/(8*(ceiling L:ℝ)) ≤ g (u S) i := by
  let h := (ceiling L:ℝ)
  let m := (p i:ℝ)+c i
  have hh : 4 ≤ h := by unfold h;exact_mod_cast half_width hL
  have hhp : 0 < h := by linarith only [hh]
  have hc : 1 ≤ (c i:ℝ) := by exact_mod_cast (encoded i).2.1
  have hm : 1 ≤ m := by unfold m;linarith only [hc,Nat.cast_nonneg (α:=ℝ) (p i)]
  have hpc : (p i:ℝ) + 1 ≤ c i := by exact_mod_cast hp
  have hm' : m ≤ 2*(c i:ℝ)-1 := by unfold m;linarith only [hpc]
  have hu : h*g (u S) i = m*w L S+(h-m)*(u S).1+h*c i*t := by
    rw [←he]
    unfold h m g w gate x sep
    rw [probe_pair];dsimp;ring
  have h₁ : |h-m| ≤ h*m := by
    rw [abs_le]
    constructor <;> nlinarith only [hh,hm,mul_le_mul_of_nonneg_left hh (show 0 ≤ m by linarith),
      mul_le_mul_of_nonneg_left hm hhp.le]
  have h₂ : m/2 + |h-m| ≤ h*c i := by
    rcases le_total m h with hz|hz
    · rw [abs_of_nonneg (sub_nonneg.mpr hz)]
      linarith only [mul_le_mul_of_nonneg_left hc hhp.le,hm]
    · rw [abs_of_nonpos (sub_nonpos.mpr hz)]
      nlinarith only [hm',hh,mul_le_mul_of_nonneg_right hh (zero_le_one.trans hc),hm,hc]
  have hlow : -(1+1/(8*h))*t*|h-m| ≤ (h-m)*(u S).1 := by
    have hq := mul_le_mul_of_nonneg_right hx (abs_nonneg (h-m))
    rw [←abs_mul] at hq
    linarith only [hq,neg_le_abs ((u S).1*(h-m))]
  have h₃ : |h-m|/(8*h) ≤ m/8 := by
    apply (div_le_iff₀ (by positivity : 0 < 8*h)).mpr
    linarith only [h₁]
  have ht' : t/8 ≤ h*g (u S) i := by
    have h₄ := mul_le_mul_of_nonneg_right h₃ ht.le
    simp only [div_eq_mul_inv,one_mul] at hlow h₄
    linarith only [hu,hlow,mul_le_mul_of_nonneg_left hw (show 0 ≤ m by linarith),
      mul_le_mul_of_nonneg_right h₂ ht.le,h₄,mul_le_mul_of_nonneg_right hm ht.le]
  apply (div_le_iff₀ (by positivity : 0 < 8*h)).mpr
  linarith only [ht']

theorem residual_small (hp : Epsilon ε) (hL : 8 ≤ L)
    {S : State} {t : ℝ} (ht : 1 ≤ t) (ha : t/2 ≤ a S)
    {i : Datum L} (hi : p i < c i) (hg : t/(8*(ceiling L:ℝ)) ≤ g (u S) i) :
    charge L ε S i ≤ weight ε i*(16*(ceiling L:ℝ)*(B L)^2/t) := by
  have hh : 0 < (ceiling L:ℝ) := by have := half_width hL; exact_mod_cast (show 0 < ceiling L by omega)
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hf : t/(16*(ceiling L:ℝ)) ≤ f S (x i) := by
    rw [f,Fin.sum_univ_one]
    change _ ≤ a S*max (g (u S) i) 0
    calc
      _ ≤ (t/2)*(t/(8*(ceiling L:ℝ))) := by
        field_simp
        nlinarith only [ht,mul_le_mul_of_nonneg_right ht ht0.le]
      _ ≤ _ := mul_le_mul ha (hg.trans (le_max_left _ _)) (by positivity) (by linarith only [ha,ht])
  unfold charge Mixed.residual
  rw [label,if_pos hi,one_mul,div_mul_eq_mul_div,mul_div_assoc']
  have hd : 0 < 1+Real.exp (f S (x i)) := by positivity
  rw [div_le_div_iff₀ hd ht0,mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (weight_pos hp.1 hp.2 i).le
  have hfp := (div_le_iff₀ (by positivity : 0 < 16*(ceiling L:ℝ))).mp hf
  have h₁ := mul_le_mul_of_nonneg_right (probe_prod i).2 ht0.le
  have h₂ := mul_le_mul_of_nonneg_left (show t ≤ 16*(ceiling L:ℝ)*(1+Real.exp (f S (x i))) by
    linarith only [hfp,mul_le_mul_of_nonneg_left (Real.add_one_le_exp (f S (x i)))
        (show 0 ≤ 16*(ceiling L:ℝ) by positivity), hh]) (sq_nonneg (B L))
  linarith only [h₁,h₂]

theorem near_slope (hp : Epsilon ε) (hL : 8 ≤ L) {S : State} {t : ℝ}
    (ht : 1 ≤ t) (he : sep (u S) = t) (hW : 16*(ceiling L:ℝ)*(B L)^2/t ≤ minWeight L ε/4)
    (hx : |(u S).1| ≤ (1+1/(8*(ceiling L:ℝ)))*t) (hw : -t/4 ≤ w L S)
    (ha : t/2 ≤ a S) : vectorField L ε S (probe L) ≤ -minWeight L ε/4 := by
  have hH := half_width hL
  have hh := (half_bounds L).1
  obtain ⟨j,⟨hpj,hcj⟩,_⟩ := encoding_bijective (L:=L) (ceiling L-1) 1
    (by omega) le_rfl (by omega) (by omega)
  have hneg : c j < p j := by rw [hpj,hcj];omega
  have htest : g (u S) j = w L S+t := by
    rw [←he]
    unfold g gate w x sep
    rw [probe_pair];simp only [hpj,hcj,Nat.cast_one,mul_one,mul_zero,add_zero]
    rw [Nat.cast_sub (by omega)]
    unfold gate
    ring
  have hl : j ∈ negMask L (u S) := by
    refine mem_filter.mpr ⟨mem_live.mpr ?_,hneg⟩
    linarith only [ht,hw,htest]
  have hapos : 0 < a S := by linarith only [ht,ha]
  have hr : minWeight L ε/2 ≤ Mixed.residual ε S j := by
    unfold Mixed.residual
    rw [negative_plain hneg,label,if_neg hneg.not_gt,neg_one_mul]
    have hf : 0 ≤ f S (x j) := by
      rw [f,Fin.sum_univ_one]
      exact mul_nonneg hapos.le (le_max_right _ _)
    exact div_le_div_of_nonneg_left (by have := hp.1; unfold minWeight; positivity)
      (by positivity) (by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hf)])
  have hu : ∑ i ∈ posMask L (u S), weight ε i ≤ 1 := by
    conv_rhs => rw [← total_weight (show 0 < L by omega) ε]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => (weight_pos hp.1 hp.2 i).le
  have hn := (hr.trans (show Mixed.residual ε S j ≤ charge L ε S j by
    unfold charge;exact le_mul_of_one_le_right (res_pos hp.1 hp.2 S j).le (probe_prod j).1)).trans
      (single_le_sum (fun i _ => (charge_pos hp S i).le) hl)
  have hq : ∑ i ∈ posMask L (u S), charge L ε S i ≤ minWeight L ε/4 := by
    calc
      _ ≤ ∑ i ∈ posMask L (u S), weight ε i*(16*(ceiling L:ℝ)*(B L)^2/t) :=
        sum_le_sum fun i hi => by
          have hpi := (mem_filter.mp hi).2
          exact residual_small hp hL ht ha hpi (near_gate hL (zero_lt_one.trans_le ht) he hx hw hpi)
      _ ≤ _ := by rw [←sum_mul]; exact (mul_le_of_le_one_left (by positivity) hu).trans hW
  rw [vectorField_diff]
  linarith only [hn,hq]

#print axioms near_slope


end MAIS.CoinLine.ParityGeneral
