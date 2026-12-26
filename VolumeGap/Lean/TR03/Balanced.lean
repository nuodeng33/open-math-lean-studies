module

public import TR03.Transfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A comparison with the balanced problem at the complementary size.
The proof uses only positive spectra and finite-dimensional real orthogonal
matrices. No asymptotic upper estimate is an input. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03
open Finset
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {k m n : ℕ} {s : ℝ}

theorem precision_y {p : ι → ℝ} (hp : Positive p) (hn : k+m = Fintype.card ι)
    (hm : 1 ≤ m) :
    y k (recip p) = (k+1:ℝ) / rho univ (m-1) p := by
  rw [y_compl (recip_pos hp) hn hm,recip_recip,rho,Nat.sub_add_cancel hm,div_div_eq_mul_div,
    mul_div_assoc]

theorem transfer_y {p : ι → ℝ} {b : κ → ℝ} (hp : Positive p) (hb : Positive b)
    (hn : k+m = Fintype.card ι) (hu : m+m = Fintype.card κ) (hm : 1 ≤ m)
    (hs : 0 < s) (hsize : (k+1:ℝ) ≤ 4*s*(m+1:ℝ))
    (h : rho univ (m-1) b ≤ 2 * rho univ (m-1) p) :
    y k (recip p) ≤ 8*s*y m (recip b) := by
  have ha := rho_pos (s := univ) (k := m-1) hp (by rw [card_univ]; omega)
  have hd := rho_pos (s := univ) (k := m-1) hb (by rw [card_univ]; omega)
  rw [precision_y hp hn hm,precision_y hb hu hm,← mul_div_assoc,div_le_div_iff₀ ha hd]
  have hv := mul_le_mul hsize h hd.le (by positivity)
  linarith only [hv]

theorem transfer_ratio {p : ι → ℝ} {b : κ → ℝ} (hp : Positive p) (hb : Positive b)
    (hi : k < Fintype.card ι) (hj : m < Fintype.card κ)
    (hx : s * x m b ≤ 5 * x k p) (hy : y k p ≤ 8*s*y m b) :
    y k p / x k p ≤ 40 * (y m b / x m b) := by
  rw [← mul_div_assoc,div_le_div_iff₀ (x_pos hp hi) (x_pos hb hj)]
  have hv := mul_le_mul_of_nonneg_right hy (x_pos hb hj).le
  have hw := mul_le_mul_of_nonneg_left hx (y_pos hb hj).le
  linarith only [hv,hw]

/-- The comparison works for each given spectrum. It explicitly produces
another positive spectrum in dimension 2m, independent of the selected set. -/
theorem spectrum_to_balanced {l : Fin n → ℝ} (hl : Positive l) (hm : 1 ≤ m)
    (hn : k+m = n) (hk : m ≤ k) :
    ∃ b : Fin (2*m) → ℝ, Positive b ∧ y k l / x k l ≤ 40 * (y m b / x m b) := by
  obtain ⟨t,d,hd,ht,ht'⟩ := choose_dyadic (n := n) (p := 2*m) (by omega) (by omega)
  let p := recip l
  have hp := recip_pos hl
  have hu : (t+1)*(2*m)+(n-(t+1)*(2*m)) = n := by omega
  let e := arrange p hu
  obtain ⟨a,ha,hM,hC,hE⟩ := arrangement hp (by omega : 0 < 2*m) hu
  obtain ⟨W⟩ := flat_exists (0 : Fin (t+1)) hd
  let b := Flat.shifted (0 : Fin (t+1)) (p ∘ e) a
  have hb : Positive b := fun i => add_pos (hp (e (.inl (0,i)))) ha
  have hN : k+m = Fintype.card (Fin n) := by rwa [Fintype.card_fin]
  have hU : m+m = Fintype.card (Fin (2*m)) := by rw [Fintype.card_fin]; omega
  let s := (Fintype.card (Fin (t+1)) : ℝ)
  have hs : 0 < s := by unfold s; rw [Fintype.card_fin]; positivity
  have hsize : (k+1:ℝ) ≤ 4*s*(m+1:ℝ) := by
    unfold s
    rw [Fintype.card_fin]
    have hr : k+1 ≤ 4*(t+1)*(m+1) := by
      have he : 4*(t+1)*(m+1) = 2*((t+1)*(2*m)) + 4*(t+1) := by ring
      omega
    exact_mod_cast hr
  have hx : s*x m (recip b) ≤ 5*x k (recip p) := lifted_x hp ha W e hE hC hN hU
  have hr := grouped_ratio e (0 : Fin (t+1)) hp
    (by rw [Fintype.card_fin]; omega : m-1 ≤ Fintype.card (Fin (2*m))) ha hM
  have hy := transfer_y hp hb hN hU hm hs hsize hr
  refine ⟨recip b,recip_pos hb,?_⟩
  have h := transfer_ratio (recip_pos hp) (recip_pos hb) (by omega : k < Fintype.card (Fin n))
    (by omega : m < Fintype.card (Fin (2*m))) hx hy
  simpa only [recip_recip] using h

theorem precision_reduction (hm : 1 ≤ m) (hn : k+m = n) (hk : m ≤ k) :
    R n k ≤ 40 * R (2*m) m := by
  have hp : Positive (fun _ : Fin n => (1:ℝ)) := fun _ => one_pos
  refine csSup_le ⟨_,_,hp,rfl⟩ ?_
  rintro _ ⟨l,hl,rfl⟩
  obtain ⟨b,hb,he⟩ := spectrum_to_balanced hl hm hn hk
  exact he.trans (mul_le_mul_of_nonneg_left (ratio_le_R (by omega) hb) (by norm_num))

/-- A general implication. The hypothesis is a separate all-spectrum
upper estimate in the smaller-selection regime, for example the estimate
stated in Holden's September 2026 Theorem 1.1. -/
theorem sqrt_transfer {C : ℝ} (hC : 0 ≤ C)
    (base : ∀ r N : ℕ, 2 ≤ r → 2*r ≤ N → R N r ≤ C * Real.sqrt r)
    (hk : 2 ≤ k) (hn : k+2 ≤ n) :
    R n k ≤ (40*C) * Real.sqrt (min k (n-k) : ℕ) := by
  rcases le_total k (n-k) with h|h
  · rw [min_eq_left h]
    exact (base _ _ hk (by omega)).trans
      (mul_le_mul_of_nonneg_right (by linarith : C ≤ 40*C) (Real.sqrt_nonneg _))
  rw [min_eq_right h,mul_assoc]
  exact (precision_reduction (m := n-k) (by omega) (by omega) h).trans
    (mul_le_mul_of_nonneg_left (base (n-k) (2*(n-k)) (by omega) le_rfl) (by norm_num))

theorem menu_comparison {l : Fin n → ℝ} (hl : Positive l) (hm : 1 ≤ m)
    (hn : k+m = n) (hk : m ≤ k) :
    ∃ b : Fin (2*m) → ℝ, Positive b ∧
      y k l / menu k (n.choose k) l ≤
        40 * (y m b / menu m ((2*m).choose m) b) := by
  obtain ⟨b,hb,h⟩ := spectrum_to_balanced hl hm hn hk
  refine ⟨b,hb,?_⟩
  have he := menu_all hl (show k ≤ Fintype.card (Fin n) by rw [Fintype.card_fin];omega)
  have hf := menu_all hb (show m ≤ Fintype.card (Fin (2*m)) by rw [Fintype.card_fin];omega)
  rw [Fintype.card_fin] at he hf
  rwa [he,hf]

end TR03
