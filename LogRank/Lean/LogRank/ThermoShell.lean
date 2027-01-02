module

public import LogRank.ThermoPrice

/-! Direct payment below the marking threshold and rotated payment above it. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Thermo

open Real Finset Square Square.Fast Square.Fast.Brook
open scoped Classical
variable {I J V : Type} [Fintype I] [Fintype J] [Fintype V]
    {d h m : ℕ} {C : ℝ} {q : FieldOf I}
    {T : Matrix I (V × Tape I h) ℝ} {ρ g : I → ℝ} {κ : V → ℝ}

def reserve (d h : ℕ) (C : ℝ) (g : I → ℝ) (q : FieldOf I) : ℝ :=
  2^12 * (C * (8^h*(d:ℝ)^h)) * (sqMean d q + load d g q)

omit [Fintype I] [Fintype V] in
private theorem scalar {a Q G N : ℝ} (hc : 0 ≤ C) (ha : 0 ≤ a)
    (hq : 0 ≤ Q) (hg : 0 ≤ G) (hn : 0 ≤ N)
    (hs : a*N ≤ 1024*(Q+G)) (d h : ℕ) :
    C*((d:ℝ)^h*(8^h*Q + a*N)) + a*(C*(2^h*(d:ℝ)^h*N)) ≤
      2^12*(C*(8^h*(d:ℝ)^h))*(Q+G) := by
  have hp : (2:ℝ)^h ≤ 8^h := by gcongr; norm_num
  have he : 1 ≤ (8:ℝ)^h := one_le_pow₀ (by norm_num)
  calc
    _ = C * (d:ℝ)^h * (8^h*Q + 1*(a*N) + 2^h*(a*N)) := by ring
    _ ≤ C * (d:ℝ)^h * (8^h*Q + 8^h*(a*N) + 8^h*(a*N)) := by gcongr
    _ = C * (8^h*(d:ℝ)^h) * (Q + 2*(a*N)) := by ring
    _ ≤ C * (8^h*(d:ℝ)^h) * (2^12*(Q+G)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hq,hg,hs]) (by positivity)
    _ = _ := by ring

theorem shell_le (hc : 0 < C) (ht : Cost T C) (hr : Turns T ρ κ C)
    (hg : 0 ≤ load d g q) (hk' : ∀ v, κ v ≤ 1)
    (hh : 1 ≤ h) (hd : h ≤ d) (hq : Within d q)
    {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) {S : Finset I} (hs : ∀ i ∈ S, ρ i < a)
    (hm : a*(∑ i ∈ S, sqMean d (part i q)) ≤ 1024*(sqMean d q + load d g q)) :
    price d κ (mask S univ T) q ≤ reserve d h C g q := by
  let F := univ.filter fun v => a ≤ κ v
  have hf : ∀ v ∈ F, a ≤ κ v := fun _ hv => (mem_filter.mp hv).2
  have hr' := hr a ha ha' S F hs hf
  have hu := emitWord_support_le hc (mask_cost S F hc.le ht) hr' ha.le
    (mask_support S F T) hh hd hq
  have hz := emitWord_direct_le hc.le (mask_cost S univ hc.le ht)
    (mask_support S univ T) hd hq
  refine (price_split hk' S ha.le).trans
    ((add_le_add hu (mul_le_mul_of_nonneg_left hz ha.le)).trans ?_)
  exact scalar hc.le ha.le (sqMean_nn _) hg
    (sum_nonneg fun _ _ => sqMean_nn _) hm d h

theorem first_le (hc : 0 < C) (ht : Cost T C)
    (hg : 0 ≤ load d g q) (hk' : ∀ v, κ v ≤ 1)
    (hd : h ≤ d) (hq : Within d q) {S : Finset I}
    (hm : 1*(∑ i ∈ S, sqMean d (part i q)) ≤ 1024*(sqMean d q + load d g q)) :
    price d κ (mask S univ T) q ≤ reserve d h C g q := by
  have hz := emitWord_direct_le hc.le (mask_cost S univ hc.le ht)
    (mask_support S univ T) hd hq
  have hn := sum_nonneg (s := S) fun i _ => sqMean_nn (N := d) (part i q)
  have hp := sqMean_nn (N := d) q
  refine (price_le hk' _).trans (hz.trans ?_)
  refine le_trans ?_ (scalar hc.le zero_le_one hp hg hn hm d h)
  rw [one_mul,one_mul]
  exact le_add_of_nonneg_left (by positivity)

end LogRank.Thermo
