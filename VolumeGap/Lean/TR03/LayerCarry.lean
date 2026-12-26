module

public import TR03.CofStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Carry a bound for adjacent layers of rank-d projections to every
rank m ≥ d. Each contraction deletes its pivot index, so the ambient
dimension and the rank both decrease by one. -/
@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TR03
open Matrix Finset Cof

variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Sq ι} {C : Finset ι}

omit [Fintype ι] in
private theorem layer_principal (P : Sq ι) (S : Finset ι) (r : ℕ) :
    layer r (principal P S) = ∑ J ∈ powersetCard r S, minor P J ^ 2 := by
  let f := Function.Embedding.subtype (fun i => i ∈ S)
  have hs : (univ : Finset S).map f = S := by
    rw [← S.attach_eq_univ]
    exact attach_map_val
  calc
    _ = ∑ J ∈ powersetCard r ((univ : Finset S).map f), minor P J ^ 2 := by
      rw [layer,powersetCard_map,sum_map]
      refine sum_congr rfl fun J _ => ?_
      have hd : (principal P (J.map f)).submatrix (J.equivMap f) (J.equivMap f) =
          principal (principal P S) J := rfl
      rw [minor,minor,← hd,det_submatrix_equiv_self]
      rfl
    _ = _ := by rw [hs]

theorem contract_layer (hp : Projection P) (hc : minor P C ≠ 0) (r : ℕ) :
    layer r (contract P C) = layer r (residual P C) := by
  rw [contract,layer_principal,layer]
  refine sum_subset (fun S hs => mem_powersetCard.mpr
    ⟨subset_univ _, (mem_powersetCard.mp hs).2⟩) ?_
  intro S hs hn
  have hsub : ¬ S ⊆ Cᶜ := fun h =>
    hn (mem_powersetCard.mpr ⟨h,(mem_powersetCard.mp hs).2⟩)
  obtain ⟨i,hi,hn'⟩ := not_subset.mp hsub
  have hC : i ∈ C := by simpa using hn'
  rw [minor_avoids hp hc hC hi,zero_pow (by decide : 2 ≠ 0)]

theorem energy_contract {i : ι} (hp : Projection P) (hc : minor P {i} ≠ 0) (r : ℕ) :
    energy (r+1) P i = minor P {i} ^ 2 * layer r (contract P {i}) := by
  rw [energy_cut hp hc,contract_layer hp hc]

theorem layer_carry {d m : ℕ} (hd : 1 ≤ d) (hdm : d ≤ m)
    (base : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {P : Sq ι}, Projection P →
      P.trace = (d:ℝ) → 3 * layer (d-1) P ≤ (Fintype.card ι : ℝ) * (d+2:ℝ) * layer d P) :
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {P : Sq ι}, Projection P → P.trace = (m:ℝ) →
      3 * (d:ℝ) * layer (m-1) P ≤
        (m:ℝ) * ((Fintype.card ι : ℝ) - (m:ℝ) + d) * (d+2:ℝ) * layer m P := by
  induction m, hdm using Nat.le_induction with
  | base =>
    intro ι _ _ P hp ht
    rw [sub_add_cancel]
    linarith only [mul_le_mul_of_nonneg_left (base hp ht) (Nat.cast_nonneg (α := ℝ) d)]
  | succ m hdm ih =>
    intro ι _ _ P hp ht
    have hm : 1 ≤ m := hd.trans hdm
    have hi (i : ι) : 3 * (d:ℝ) * energy m P i ≤
        (m:ℝ) * ((Fintype.card ι : ℝ) - (m+1:ℝ) + d) * (d+2:ℝ) * energy (m+1) P i := by
      by_cases hc : minor P {i} = 0
      · rw [energy_zero hp hc,energy_zero hp hc,mul_zero,mul_zero]
      have ht' : (contract P {i}).trace = (m:ℝ) := by
        rw [contract_trace hp hc,ht,card_singleton,Nat.cast_one,Nat.cast_succ,add_sub_cancel_right]
      have hr := ih (contract_proj hp hc) ht'
      rw [Fintype.card_coe,card_compl,Nat.cast_sub (card_le_univ _),card_singleton,
        Nat.cast_one] at hr
      have hs := energy_contract hp hc (m-1)
      rw [Nat.sub_add_cancel hm] at hs
      rw [hs,energy_contract hp hc]
      linarith only [mul_le_mul_of_nonneg_left hr (sq_nonneg (minor P {i}))]
    have hs := sum_le_sum (s := univ) fun i _ => hi i
    rw [← mul_sum,← mul_sum,energy_sum,energy_sum,Nat.cast_succ] at hs
    rw [Nat.succ_sub_one,Nat.cast_succ]
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (show 0 < m from hm) : (0:ℝ) < m)
    linarith only [hs]

end TR03