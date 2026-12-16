import ParityGeneralFields
import ParityGeneralTriangle
import ParityGeneralTieCount
/-! # Negative ties have uniformly positive one-sided gate increments -/
noncomputable section
namespace MAIS.CoinLine.ParityGeneral
open Mixed Finset Filter Real Set
open scoped Topology
open Parity (State a u sep dominated_increment convergence_of_increment sign_persistence)

variable {L : ℕ} {ε : ℝ}


theorem path_moment (F : Finset (Datum L)) :
    sep (moments L ε F) = ∑ i ∈ F, weight ε i/2 * label i * disk i := by
  unfold sep moments disk
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem positive_pair_product (i j : Datum L) : 0 ≤ ip (x i) (x j) := (x_ip i j).trans' zero_le_one

theorem probe_pair_positive (i : Datum L) : 0 ≤ ip (x i) (probe L) := by
  rw [probe_pair]
  simp only [ip,x,mul_zero,add_zero]
  positivity

theorem later_loss_bound (hp : Epsilon ε) {U : Hidden} {F : Finset (Datum L)}
    (hF : later L U F) (z : Point) (hprod : ∀ i : Datum L, 0 ≤ ip (x i) z)
    {T : ℝ} (hT : 0 ≤ T) (hmax : ∀ i ∈ negTies L U, ip (x i) z ≤ T) :
    maskField L ε (live L U) z - (negTies L U).card*(minWeight L ε/2)*T ≤ maskField L ε F z := by
  classical
  let c0 := minWeight L ε/2
  have hc0 : 0 ≤ c0 := by have := hp.1; unfold c0 minWeight;positivity
  let A := F \ live L U
  let N := A.filter fun i => c i < p i
  have hN : N ⊆ negTies L U := by
    intro i hi
    obtain ⟨hh,hp⟩ := mem_filter.mp hi
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hh
    exact mem_filter.mpr ⟨mem_univ _,hp,hF.2 i hi hn⟩
  let v (i : Datum L) := weight ε i/2*label i*ip (x i) z
  have hb (i : Datum L) (hi : i ∈ A) :
      -(if i ∈ N then c0*T else 0) ≤ v i := by
    rcases lt_or_gt_of_ne (encoded i).2.2.2.1 with h|h
    · have hi' : i ∉ N := fun h' => h.not_gt (mem_filter.mp h').2
      unfold v label
      rw [if_neg hi',if_pos h,neg_zero,mul_one]
      exact mul_nonneg (by have := weight_pos hp.1 hp.2 i; positivity) (hprod i)
    · have hi' : i ∈ N := mem_filter.mpr ⟨hi,h⟩
      unfold v label
      rw [if_pos hi',if_neg h.not_gt,negative_plain h,mul_neg_one,neg_mul,neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_left (hmax i (hN hi')) hc0
  have hs := sum_le_sum (s:=A) hb
  simp only [sum_neg_distrib] at hs
  have hh : (∑ i ∈ A, if i ∈ N then c0*T else 0) = (N.card:ℝ)*(c0*T) := by
    rw [←sum_filter]
    have hN' : A.filter (fun i => i ∈ N) = N := by
      ext i
      simp only [mem_filter,N,and_iff_right_iff_imp]
      tauto
    rw [hN',sum_const,nsmul_eq_mul]
  rw [hh] at hs
  have hd := sum_sdiff hF.1 (f:=v)
  have hj := mul_le_mul_of_nonneg_right (show (N.card:ℝ) ≤ (negTies L U).card by
    exact_mod_cast Finset.card_le_card hN) (mul_nonneg hc0 hT)
  unfold maskField
  unfold c0 at hs hj
  linarith only [hs,hd,hj]

theorem tied_row_bound {U : Hidden} {l : ℝ} (hl : -1/2 < l) (hs : widthShape L U l)
    (hb : U.2.1 ≠ 0) {i : Datum L} (ht : g U i = 0) (j : Datum L) :
    ip (x i) (x j) ≤ 1+2*(hR L)^2+3*hR L*c i := by
  have he := tie_eq hs hb ht
  have hc : 0 ≤ (c i:ℝ) := Nat.cast_nonneg _
  have hp : (p i:ℝ) ≤ hR L + (c i:ℝ)/2 := by
    linarith only [he,mul_le_mul_of_nonneg_right hl.le hc]
  have h₁ : (p j:ℝ) ≤ 2*hR L := by exact_mod_cast ((encoded j).1.trans (half_bounds L).2.1)
  have h₂ : (c j:ℝ) ≤ 2*hR L := by exact_mod_cast ((encoded j).2.2.1.trans (half_bounds L).2.1)
  unfold ip x
  linarith only [mul_le_mul hp h₁ (Nat.cast_nonneg _) (by positivity),mul_le_mul_of_nonneg_left h₂ hc]

theorem forced_negative_ties (hp : Epsilon ε) (hL : 8 ≤ L) {U : Hidden} {l : ℝ}
    (hlm : -1/2 < l) (hlm' : l < 0) (hs : widthShape L U l) (hb : 0 < U.2.1)
    (he : balanced L ε U) (hz : 0 < maskField L ε (live L U) (probe L))
    {i : Datum L} (hi : i ∈ negTies L U) {F : Finset (Datum L)} (hF : later L U F) :
    0 < maskField L ε F (x i) := by
  let h := hR L
  let c₀ : ℝ := c i
  let k := minWeight L ε/2
  let T : ℝ := 1+2*h^2+3*h*c₀
  have ht : g U i = 0 := (mem_filter.mp hi).2.2
  have hg := mask_gate hL hs hb.ne' hlm ht he (show later L U (live L U) from
    ⟨Finset.Subset.rfl,fun _ hi hj => (hj hi).elim⟩)
  have hsep : k*h*(h-1)^2 ≤ sep (moments L ε (live L U)) := by
    have hn : h ≤ L := by unfold h;exact_mod_cast (half_bounds L).1
    have hn₀ : 0 ≤ h-1 := by
      have h4 : 4 ≤ h := by unfold h;exact_mod_cast half_width hL
      linarith only [h4]
    have hn₁ : h-1 ≤ ((L-ceiling L:ℕ):ℝ) := by
      have h' : ceiling L ≤ L-ceiling L+1 := by unfold ceiling;omega
      unfold h
      exact_mod_cast (show (ceiling L:ℝ) ≤ ((L-ceiling L:ℕ):ℝ)+1 by exact_mod_cast h') |> sub_le_iff_le_add.mpr
    rw [path_moment (L:=L) (ε:=ε)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn₀ hn₁ 2) (by
      have := hp.1; unfold h k minWeight;positivity)).trans (tri_lower (U:=U) hp hL hlm hs hb)
  have hk : 0 < k := by
    have hp' := hp.1
    have ht : 0 < L := by omega
    unfold k minWeight
    positivity
  have h4 : 4 ≤ h := by unfold h;exact_mod_cast half_width hL
  have hc : 3 ≤ c₀ := by unfold c₀;exact_mod_cast tie_coin_big hs hb.ne' hlm hlm' ht
  have hpF : 1 < coeffF L l := by
    unfold coeffF
    apply (lt_div_iff₀ (den_pos hL hlm)).mpr
    unfold den
    nlinarith only [sq_nonneg l,hlm']
  have hmain : c₀*(k*h*(h-1)^2) ≤ maskField L ε (live L U) (x i) := by
    rw [hg]
    have hfp := (mul_le_mul_of_nonneg_right hpF.le
       (show 0 ≤ k*h*(h-1)^2 by
         have hz : 0 ≤ h := by linarith only [h4]
         positivity)).trans
      (mul_le_mul_of_nonneg_left hsep (zero_le_one.trans hpF.le))
    linarith only [
      mul_le_mul_of_nonneg_left hfp (show 0 ≤ c₀ by linarith only [hc]),
      mul_pos (coeffs hL hlm i).1 hz]
  have hT : 0 ≤ T := by
    have hh : 0 ≤ h := by linarith only [h4]
    have hc' : 0 ≤ c₀ := by linarith only [hc]
    unfold T
    positivity
  have hj := later_loss_bound hp hF (x i) (fun j => positive_pair_product j i) hT
    (fun j _ => by
      rw [show ip (x j) (x i) = ip (x i) (x j) by unfold ip;ring]
      exact tied_row_bound hlm hs hb.ne' ht j)
  have hn := mul_le_mul_of_nonneg_right (tie_count hs hb.ne' hlm hlm' hL)
    (mul_nonneg hk.le hT)
  have hp0 : (h-1)/2*T < c₀*h*(h-1)^2 := by
    have h₀ : 0 < 4*h^2-15*h-1 := by
      nlinarith only [h4,sq_nonneg (h-4)]
    have h₁ : 0 ≤ (c₀-3)*h*(2*h-5) := by
      exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hc) (by linarith only [h4])) (by linarith only [h4])
    have h₂ : 0 < 2*c₀*h*(h-1)-T := by unfold T;linarith only [h₀,h₁]
    linarith only [mul_pos h₂ (show 0 < h-1 by linarith only [h4])]
  change maskField L ε (live L U) (x i) - (negTies L U).card*k*T ≤ maskField L ε F (x i) at hj
  change (negTies L U).card*(k*T) ≤ (h-1)/2*(k*T) at hn
  linarith only [hj,hn,hmain,mul_lt_mul_of_pos_left hp0 hk]

#print axioms forced_negative_ties


end MAIS.CoinLine.ParityGeneral
