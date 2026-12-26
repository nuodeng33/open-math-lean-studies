module

public import TR03.ShiftSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Move the mass outside any 2k coordinates into a uniform shift on them.
A cross-multiplied comparison avoids division by possibly zero tail coefficients. -/
@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TR03
open Finset
variable {ι : Type*} {l : ι → ℝ} {k : ℕ}

namespace Shift

theorem tail_step (s : Finset ι) (hl : Positive l) (j : ℕ) :
    ((j:ℝ)+1)*elem s (j+1) l ≤ (∑ i ∈ s, l i)*elem s j l := by
  classical
  induction s using Finset.induction_on generalizing j with
  | empty => simp
  | @insert i s hi ih =>
    rw [elem_insert hi,sum_insert hi]
    cases j with
    | zero =>
      have hp := ih 0
      simp only [Nat.cast_zero,zero_add,elem_zero,one_mul,mul_one] at hp ⊢
      linarith only [hp]
    | succ j =>
      rw [elem_insert hi,Nat.cast_succ]
      have h' := ih (j+1)
      rw [Nat.cast_succ] at h'
      linarith only [h',mul_le_mul_of_nonneg_left (ih j) (hl i).le,
        mul_nonneg (sq_nonneg (l i)) (elem_nonneg (s := s) (fun a _ => (hl a).le) j)]

theorem majorant_step (l : ι → ℝ) {d : ℝ} (hd : 0 ≤ d) (k j : ℕ) :
    ((k:ℝ)*d) * coeff ∅ l d (k+1) j ≤ ((j:ℝ)+1) * coeff ∅ l d (k+1) (j+1) := by
  have he : ((k:ℝ)+j+1) * ((k+j).choose j : ℝ) =
      ((k+j+1).choose (j+1) : ℝ) * ((j:ℝ)+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq (k+j) j
  rw [empty,empty,Nat.multichoose_eq,Nat.multichoose_eq,show k+1+j-1=k+j by omega,
    show k+1+(j+1)-1=k+j+1 by omega,pow_succ]
  have hh : 0 ≤ ((k+j).choose j : ℝ) * d^(j+1) := by positivity
  have hp : 0 ≤ ((j:ℝ)+1) * (((k+j).choose j : ℝ) * d^(j+1)) :=
    mul_nonneg (by positivity) hh
  rw [pow_succ] at hp
  have ht := congrArg (fun x : ℝ => x * (d^j*d)) he
  linarith only [hp,ht]

theorem initial_order (t : Finset ι) (hl : Positive l) {d : ℝ}
    (hd : 0 ≤ d) (hm : ∑ u ∈ t, l u ≤ (k:ℝ)*d) (i j : ℕ) (h : i ≤ j) :
    elem t j l * coeff ∅ l d (k+1) i ≤ coeff ∅ l d (k+1) j * elem t i l := by
  induction j, h using Nat.le_induction with
  | base => exact le_of_eq (mul_comm _ _)
  | succ j _ ih =>
    have hn (u : ℕ) : 0 ≤ elem t u l := elem_nonneg (fun a _ => (hl a).le) u
    have hc : 0 ≤ coeff ∅ l d (k+1) i := by rw [empty]; positivity
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (j:ℝ)+1)
    calc
      _ = (((j:ℝ)+1)*elem t (j+1) l) * coeff ∅ l d (k+1) i := (mul_assoc _ _ _).symm
      _ ≤ ((k:ℝ)*d * elem t j l) * coeff ∅ l d (k+1) i :=
        mul_le_mul_of_nonneg_right
          ((tail_step t hl j).trans (mul_le_mul_of_nonneg_right hm (hn j))) hc
      _ = (k:ℝ)*d * (elem t j l * coeff ∅ l d (k+1) i) := mul_assoc _ _ _
      _ ≤ (k:ℝ)*d * (coeff ∅ l d (k+1) j * elem t i l) :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      _ ≤ _ := by
        rw [← mul_assoc,← mul_assoc]
        exact mul_le_mul_of_nonneg_right (majorant_step l hd k j) (hn i)

/-- Adding the same positive coordinate to both generating series preserves
the order of all coefficient ratios. -/
theorem coeff_order [DecidableEq ι] (s t : Finset ι) (hs : Disjoint s t)
    (hl : Positive l) {d : ℝ} (hd : 0 ≤ d) (hm : ∑ u ∈ t, l u ≤ (k:ℝ)*d)
    (i j : ℕ) (h : i ≤ j) :
    elem (s ∪ t) j l * coeff s l d (k+1) i ≤
      coeff s l d (k+1) j * elem (s ∪ t) i l := by
  induction s using Finset.induction_on generalizing i j with
  | empty =>
    rw [empty_union]
    exact initial_order t hl hd hm i j h
  | @insert a s ha ih =>
    have hd' : Disjoint s t := disjoint_left.mpr fun u hu =>
      disjoint_left.mp hs (mem_insert_of_mem hu)
    have hx : a ∉ s ∪ t := fun hv => (mem_union.mp hv).elim ha
      (disjoint_left.mp hs (mem_insert_self _ _))
    by_cases hh : i = j
    · subst j
      exact le_of_eq (mul_comm _ _)
    cases j with
    | zero => omega
    | succ j =>
      rw [insert_union,elem_insert hx,insert_coeff ha]
      cases i with
      | zero =>
        rw [degree_zero,elem_zero,mul_one,mul_one]
        have h₁ := ih hd' 0 (j+1) (by omega)
        have h₂ := ih hd' 0 j (by omega)
        simp only [degree_zero,elem_zero,mul_one] at h₁ h₂
        exact add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (hl a).le)
      | succ i =>
        rw [elem_insert hx,insert_coeff ha]
        linarith only [ih hd' (i+1) (j+1) h,
          mul_le_mul_of_nonneg_left (ih hd' i (j+1) (by omega)) (hl a).le,
          mul_le_mul_of_nonneg_left (ih hd' (i+1) j (by omega)) (hl a).le,
          mul_le_mul_of_nonneg_left (ih hd' i j (by omega)) (sq_nonneg (l a))]

end Shift

/-- An arbitrary disjoint tail of mass at most k d can be replaced by adding
d to each of 2k coordinates, at a factor of at most 5/2 in the ratio. -/
theorem rho_shift_of_mass [DecidableEq ι] {s t : Finset ι} (hl : Positive l) (hk : 2 ≤ k)
    (hs : s.card = 2*k) (hst : Disjoint s t) {d : ℝ} (hd : 0 ≤ d)
    (hm : ∑ u ∈ t, l u ≤ (k:ℝ)*d) :
    rho (s ∪ t) k l ≤ (5/2:ℝ) * rho s k (fun i => l i + d) := by
  have hpos : Positive (fun i => l i+d) := fun i => add_pos_of_pos_of_nonneg (hl i) hd
  have hcard : k ≤ s.card := by omega
  have hcard' : k ≤ (s ∪ t).card := hcard.trans (card_le_card subset_union_left)
  rw [rho,rho,← mul_div_assoc,div_le_div_iff₀ (elem_pos hl hcard') (elem_pos hpos hcard)]
  have h := Shift.coeff_order s t hst hl hd hm k (k+1) (by omega)
  have ht := Shift.top_bound s hl hd hk
  rw [Shift.at_degree s l d (k+1) k (by omega)] at h
  rw [Shift.at_degree s l d k (k+1) (by omega)] at ht
  exact h.trans (mul_le_mul_of_nonneg_right ht (elem_pos hl hcard').le)

/-- Scalar comparison on an arbitrary embedded core of 2k entries.
The additive shift is the sum outside the core divided by k. -/
theorem rho_shift [Fintype ι] [DecidableEq ι] (hl : Positive l) (hk : 2 ≤ k)
    (e : Fin (2*k) ↪ ι) :
    rho univ k l ≤ (5/2:ℝ) * rho univ k
      (fun i => l (e i) + (∑ j ∈ (univ.map e)ᶜ, l j) / (k:ℝ)) := by
  let s := univ.map e
  let M := ∑ i ∈ sᶜ, l i
  have hM : 0 ≤ M := sum_nonneg fun i _ => (hl i).le
  have hk' : (0:ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hm : M ≤ (k:ℝ) * (M/(k:ℝ)) := (mul_div_cancel₀ M hk'.ne').ge
  have hs : s.card = 2*k := by rw [card_map,card_univ,Fintype.card_fin]
  have h := rho_shift_of_mass hl hk hs disjoint_compl_right (div_nonneg hM hk'.le) hm
  rw [union_compl] at h
  unfold rho at h
  dsimp only [s] at h
  rw [elem_embedding,elem_embedding] at h
  exact h

/-- To use a smaller shift, it suffices to dominate the mass shift coordinatewise. -/
theorem rho_shift_scaled [Fintype ι] [DecidableEq ι] (hl : Positive l) (hk : 2 ≤ k)
    (e : Fin (2*k) ↪ ι) {b c : ℝ} (hb : 0 ≤ b) (hc : 0 < c)
    (he : ∀ i, l (e i) + (∑ j ∈ (univ.map e)ᶜ, l j) / (k:ℝ) ≤ c * (l (e i) + b)) :
    rho univ k l ≤ ((5/2:ℝ) * c) * rho univ k (fun i => l (e i) + b) := by
  have h₁ : Positive (fun i => l (e i) + (∑ j ∈ (univ.map e)ᶜ, l j) / (k:ℝ)) := by
    intro i
    exact add_pos_of_pos_of_nonneg (hl _)
      (div_nonneg (sum_nonneg fun j _ => (hl j).le) (by positivity))
  have h₂ : Positive (fun i => c * (l (e i) + b)) :=
    fun i => mul_pos hc (add_pos_of_pos_of_nonneg (hl _) hb)
  have hm := rho_mono (s := univ) h₁ h₂ (fun i _ => he i) k
    (by rw [card_univ,Fintype.card_fin]; omega)
  rw [rho_smul _ k (fun i => l (e i) + b) hc] at hm
  rw [mul_assoc]
  exact (rho_shift hl hk e).trans (mul_le_mul_of_nonneg_left hm (by positivity))

end TR03
