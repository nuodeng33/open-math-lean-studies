module

public import TR03.ClipEstimate
public import TR03.ClipMiss
public import TR03.ClipTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Spectral preprocessing in the balanced upper bound.
The adversary's orientation is common to all subsets throughout. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03.Clip
open Matrix Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {i j : ι} {l : ι → ℝ} {k : ℕ}


private theorem rescale (hl : Positive l) {S H : Finset ι} (hh : H ⊆ S)
    {b : ℝ} (hb : 0 < b) {z : ℝ} (hz : z*b ≤ ∑ i ∈ Sᶜ, min b (l i)) :
    z ≤ ∑ i : ↥(Hᶜ), min 1 (l i.val / b) := by
  have hs : Sᶜ ⊆ Hᶜ := compl_subset_compl.mpr hh
  have ht := hz.trans (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => le_min hb.le (hl i).le))
  apply le_of_mul_le_mul_right _ hb
  refine ht.trans_eq ?_
  rw [sum_mul]
  have he (i : ι) : min 1 (l i / b) * b = min b (l i) := by
    rw [min_mul_of_nonneg _ _ hb.le,one_mul,div_mul_cancel₀ _ hb.ne']
  simp_rw [he]
  exact (sum_finset_coe (fun i => min b (l i)) (Hᶜ : Finset ι)).symm

theorem clip (l : ι → ℝ) (hl : Positive l) (h : Fintype.card ι = 2*k)
    (hk : 64 ≤ k) (hx : x k l < (k:ℝ) * b k l) :
    ∃ (H : Finset ι) (p : ℕ), 3*k ≤ 4*H.card ∧ H.card ≤ k ∧ k ≤ H.card + p ∧
      2*p ≤ k ∧ k ≤ p^2 ∧ (∀ i ∈ H, a k l ≤ l i) ∧
      2^18 * (p:ℝ) ≤ ∑ i : ↥(Hᶜ), min 1 (l i.val / b k l) := by
  have hn : k < Fintype.card ι := by omega
  have hk₀ : 0 < k := by omega
  obtain ⟨S,hS,ho⟩ := top_set l hn.le
  let H := S.filter (fun i => a k l ≤ l i)
  have hh : H ⊆ S := filter_subset _ _
  have ht : Sᶜ.Nonempty := card_pos.mp (by rw [card_compl,hS]; omega)
  have hu (i : ι) (hi : i ∈ H) : a k l ≤ l i := (mem_filter.mp hi).2
  have hsmall (i : ι) (hi : i ∈ S \ H) : l i ≤ (d k:ℝ) * rho univ k l := by
    obtain ⟨hi₁,hi₂⟩ := mem_sdiff.mp hi
    exact le_of_not_ge (fun h' => hi₂ (mem_filter.mpr ⟨hi₁,h'⟩))
  have hd : (1:ℝ) ≤ d k := by exact_mod_cast d_pos k
  have hc := missed_count hl hS hd hsmall
  obtain ⟨ht₀,ht₁⟩ := tail_bounds hl hk₀ hS ho
  have hm := miss_cost hl hn hc ht₀
  have hq := q_small hl hn hm (ht₁.trans hx.le)
  have he := card_sdiff_add_card_eq_card hh
  have hs := d_le hk
  have hpow := (d_sq k).trans (Nat.pow_le_pow_left (le_max_right (S \ H).card (d k)) 2)
  refine ⟨H,max (S \ H).card (d k),by omega,by omega,by omega,by omega,hpow,hu,?_⟩
  have hb := b_pos hl hn
  have h₁ := cap_control hl hk₀ (a_pos hl hn) hb hx hS ht ho hh hu
  apply rescale hl hh hb
  exact (mass hl hn hm).trans (by linarith only [h₁])

end TR03.Clip
