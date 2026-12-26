module

public import TR03.WalshOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The off-core mass is exactly the sum of all contrast and leftover masses.
The ordered Walsh estimate can therefore be used on just the lightest group. -/
@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TR03.Walsh
open Finset

variable {ι γ κ ν : Type*}

def topEmbedding (e : Space γ κ ν ≃ ι) (z : γ) : κ ↪ ι where
  toFun := fun g => e (.inl (z,g))
  inj' := fun _ _ h => congrArg Prod.snd (Sum.inl.inj (e.injective h))

theorem tail_mass [Fintype ι] [Fintype γ] [Fintype κ] [Fintype ν] [DecidableEq ι]
    [DecidableEq γ] (e : Space γ κ ν ≃ ι) (z : γ) (l : ι → ℝ) :
    ∑ i ∈ (univ.map (topEmbedding e z))ᶜ, l i =
      (∑ g, Flat.contrast z (l ∘ e) g) + ∑ j, l (e (.inr j)) := by
  have h := sum_add_sum_compl (univ.map (topEmbedding e z)) l
  rw [sum_map,← Equiv.sum_comp e l,Fintype.sum_sum_type,Fintype.sum_prod_type_right] at h
  have hh (g : κ) : ∑ v, l (e (.inl (v,g))) =
      l (topEmbedding e z g) + Flat.contrast z (l ∘ e) g := by
    rw [← add_sum_erase univ _ (mem_univ z)]
    rfl
  simp only [hh,sum_add_distrib,add_assoc] at h
  exact add_left_cancel h

theorem tail_bounds [Fintype ι] [Fintype γ] [Fintype κ] [Fintype ν] [DecidableEq ι]
    [DecidableEq γ] {e : Space γ κ ν ≃ ι} {z : γ} {l : ι → ℝ} (hl : Positive l)
    (hN : Fintype.card ν ≤ Fintype.card γ * Fintype.card κ)
    {c a : ℝ} (hc : 0 ≤ c) (hlo : ∀ g, 3*a ≤ Flat.contrast z (l ∘ e) g)
    (hhi : ∀ g, Flat.contrast z (l ∘ e) g ≤ c)
    (he : ∀ j, (Fintype.card γ : ℝ) * l (e (.inr j)) ≤ c) :
    (Fintype.card κ : ℝ)*(3*a) ≤ ∑ i ∈ (univ.map (topEmbedding e z))ᶜ, l i ∧
    (∑ i ∈ (univ.map (topEmbedding e z))ᶜ, l i) ≤ 2*(Fintype.card κ : ℝ)*c := by
  have h₁ := sum_le_sum (s := univ) (fun i _ => hlo i)
  have h₂ := sum_le_sum (s := univ) (fun i _ => hhi i)
  have h₃ := sum_le_sum (s := univ) (fun i _ => he i)
  simp only [sum_const,nsmul_eq_mul,card_univ,← mul_sum] at h₁ h₂ h₃
  have hN' : (Fintype.card ν : ℝ) ≤ (Fintype.card γ : ℝ)*Fintype.card κ :=
    by exact_mod_cast hN
  have h₄ : ∑ j, l (e (.inr j)) ≤ (Fintype.card κ : ℝ)*c := by
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨z⟩) :
      (0:ℝ) < Fintype.card γ)
    rw [← mul_assoc]
    exact h₃.trans (mul_le_mul_of_nonneg_right hN' hc)
  rw [tail_mass]
  exact ⟨h₁.trans (le_add_of_nonneg_right (sum_nonneg fun _ _ => (hl _).le)),
    by linarith only [h₂,h₄]⟩

variable {t p b : ℕ}

theorem floor_of_column {v : Layout t p b → ℝ} (hv : Positive v) {g : Fin p}
    (h : Antitone (fun i => v (.inl (i,g))))
    (hmin : ∀ (i : Fin (t+1)) j, v (.inl (i,g)) ≤ v (.inl (i,j)))
    {W : Flat (0 : Fin (t+1))} (hw : Ordered W) :
    W.PairFloor v (max 0 (mass v g/3 - v (.inl (0,g)))) := by
  intro j x y
  refine max_le (sum_nonneg fun r _ => by split; exact (hv _).le; exact le_rfl) ?_
  have he := hw _ h (fun _ => (hv _).le) x y
  conv_rhs at he =>
    rw [← add_sum_erase _ _ (mem_univ (0 : Fin (t+1))),W.top,W.top,ite_eq_left rfl]
  refine le_trans (b := ∑ i ∈ univ.erase (0 : Fin (t+1)),
    if W.entry i x = W.entry i y then v (.inl (i,g)) else 0) ?_ ?_
  · unfold mass
    linarith only [he]
  refine sum_le_sum fun i _ => ?_
  split
  · exact hmin i j
  exact le_rfl

theorem lower_contrast {v : Layout t p b → ℝ} (hv : Positive v) {g : Fin p}
    (hmin : ∀ (i : Fin (t+1)) j, v (.inl (i,g)) ≤ v (.inl (i,j))) (j : Fin p) :
    3*max 0 (mass v g/3 - v (.inl (0,g))) ≤ Flat.contrast 0 v j := by
  have hn : 0 ≤ Flat.contrast 0 v j := sum_nonneg fun i _ => (hv _).le
  have he : mass v g = v (.inl (0,g)) + Flat.contrast 0 v g := by
    unfold mass
    rw [← add_sum_erase _ _ (mem_univ (0 : Fin (t+1)))]
    rfl
  have hu : Flat.contrast 0 v g ≤ Flat.contrast 0 v j :=
    sum_le_sum fun i _ => hmin i j
  rcases max_choice 0 (mass v g/3 - v (.inl (0,g))) with h | h
  · rw [h,mul_zero]
    exact hn
  rw [h]
  linarith only [he,hu,hv (.inl (0,g))]

end TR03.Walsh
