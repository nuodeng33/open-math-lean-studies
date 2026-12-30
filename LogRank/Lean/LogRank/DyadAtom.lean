module

public import LogRank.DyadFinish

/-! The finite subgroup minimum controls any prescribed atom of a sum
of independent variables. The laws may differ between coordinates. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Dyad

open Finset Real Spread
open scoped Classical

variable {A B C D G I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype G] [Fintype I]

variable [AddCommGroup G]

theorem independent_atom (ht : Binary G) {m : ℕ} (p : Fin m → Law G)
    (K D C : ℝ) (hC : 3089 ≤ C) (hK : C-1 ≤ K)
    (h : ∀ (U : AddSubgroup G) (z : Fin m → G),
      0 < ∏ i, slice (p i) U (z i) →
      D ≤ K*size U - log (∏ i, slice (p i) U (z i))) (a : G) :
    (∑ z : Fin m → G, if ∑ i, z i = a then ∏ i, (p i).val (z i) else 0) ≤
      exp (-D/(K+C)) := by
  rw [← hit_weight p a]
  by_cases hp : 0 < weight (draws p) (hit m a)
  · have hk : 0 ≤ K := by linarith only [hK,hC]
    have hl : K+3088 ≤ K+C-1 := by linarith only [hC]
    have hu : K+C-1 ≤ 2*K := by linarith only [hK]
    obtain ⟨U,z,hz,hb⟩ := certificate ht hk hl hu hp
    have hh := (h U z hz).trans hb
    rw [← log_le_iff_le_exp hp,le_div_iff₀ (by linarith only [hk,hC])]
    linarith only [hh]
  exact (le_of_not_gt hp).trans (exp_pos _).le

theorem maximum_slice (p : Law G) (U : AddSubgroup G) :
    ∃ a, 0 < slice p U a ∧ ∀ x, slice p U x ≤ slice p U a := by
  obtain ⟨a,_,ha⟩ := exists_max_image univ (slice p U) univ_nonempty
  obtain ⟨b,hb⟩ := slice_witness p U
  exact ⟨a,hb.trans_le (ha b (mem_univ _)),fun x => ha x (mem_univ _)⟩

theorem repeated_cost (p : Law G) (m : ℕ) (K D : ℝ)
    (h : ∀ (U : AddSubgroup G) (a : G) (c : ℝ), 0 ≤ c →
      (∑ x, if x-a ∈ U then p.val x else 0) ≥ exp (-c) →
      D ≤ K*log (Nat.card U)+m*c)
    (U : AddSubgroup G) (z : Fin m → G) (hz : 0 < ∏ i, slice p U (z i)) :
    D ≤ K*size U - log (∏ i, slice p U (z i)) := by
  obtain ⟨a,ha,hs⟩ := maximum_slice p U
  have hc : 0 ≤ -log (slice p U a) := neg_nonneg.mpr (log_nonpos ha.le (slice_le_one p U a))
  have hd := h U a _ hc (by rw [neg_neg,exp_log ha]; exact le_rfl)
  have hh : ∏ i, slice p U (z i) ≤ (slice p U a)^m := by
    apply (prod_le_prod₀ (s := univ) (fun i _ => slice_nonneg p U (z i))
      (fun i _ => hs (z i))).trans
    rw [prod_const,card_univ,Fintype.card_fin]
  have he := log_le_log hz hh
  rw [Real.log_pow] at he
  unfold size
  linarith only [he,hd]

end LogRank.Dyad
