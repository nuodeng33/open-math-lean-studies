import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace JointSlope
open Finset
noncomputable section

variable {I : Type*} [Fintype I] {E : I → I → Prop} {w s t m u : I → ℝ}

def Upper (E : I → I → Prop) (S : Finset I) :=
  ∀ i j, E i j → i ∈ S → j ∈ S

def stable (E : I → I → Prop) (m : I → ℝ) :=
  (∑ i, m i) = 0 ∧ ∀ S : Finset I, Upper E S → S.Nonempty → S ≠ univ → (∑ i ∈ S, m i) < 0

def rising (E : I → I → Prop) (u : I → ℝ) :=
  ∀ i j, E i j → u i ≤ u j

def pos (u : I → ℝ) := univ.filter (fun i => 0 < u i)

theorem onPos (i : I) : i ∈ pos u ↔ 0 < u i := by simp [pos]

theorem levels (hm : stable E m) (hu : rising E u) (hn : ∀ i, 0 ≤ u i)
    (hz : ∃ i, u i = 0) (hs : (pos u).Nonempty) :
    (∑ i, m i * u i) < 0 := by
  classical
  suffices goal : ∀ n : ℕ, ∀ v : I → ℝ, rising E v → (∀ i, 0 ≤ v i) → (∃ i, v i = 0) →
      (pos v).Nonempty → (pos v).card = n → (∑ i, m i * v i) < 0 by
    exact goal _ u hu hn hz hs rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v hv hp hx hne he
    obtain ⟨o,ho⟩ := hx
    have hclosed : Upper E (pos v) :=
      fun i j h hij => (onPos j).mpr (lt_of_lt_of_le ((onPos i).mp hij) (hv i j h))
    have hproper : pos v ≠ univ := by
      intro h
      have ht := (onPos (u:=v) o).mp (by rw [h]; exact mem_univ _)
      exact (ne_of_lt ht) ho.symm
    have hc := hm.2 _ hclosed hne hproper
    obtain ⟨k,hk,hmin⟩ := exists_min_image (pos v) v hne
    have h0 := (onPos k).mp hk
    let f (i : I) := max (v i-v k) 0
    have hr : pos f ⊂ pos v := by
      constructor
      · intro i hi
        have ht := (onPos i).mp hi
        exact (onPos i).mpr (by
          have hpos : 0 < v i-v k := by simpa [f] using ht
          exact lt_trans h0 (sub_pos.mp hpos))
      · intro hh
        have ht := (onPos k).mp (hh hk)
        simp [f] at ht
    have hf : (∑ i, m i * f i) ≤ 0 := by
      by_cases ht : (pos f).Nonempty
      · refine (ih _ (he ▸ card_lt_card hr) f ?_ (fun _ => le_max_right _ _)
          ⟨k,by simp [f]⟩ ht rfl).le
        intro i j hij
        exact max_le_max (sub_le_sub (hv i j hij) le_rfl) le_rfl
      · have hf : ∀ i, f i = 0 := fun i => le_antisymm
          (not_lt.mp (fun ha => ht ⟨i,(onPos i).mpr ha⟩)) (le_max_right _ _)
        simp [hf]
    have id (i : I) : v i = f i + (if 0 < v i then v k else 0) := by
      by_cases hi : 0 < v i
      · rw [ite_eq_left hi,show f i = v i-v k from max_eq_left
          (sub_nonneg.mpr (hmin i ((onPos i).mpr hi))),sub_add_cancel]
      · have hv0 := le_antisymm (not_lt.mp hi) (hp i)
        simp [hv0,f,h0.le]
    have ht : (∑ i, m i * v i) = (∑ i, m i*f i) + (∑ i ∈ pos v, m i) * v k := by
      rw [sum_mul,pos,sum_filter,←sum_add_distrib]
      apply sum_congr rfl
      intro i _
      conv_lhs => rw [id i]
      rw [mul_add,mul_ite,mul_zero]
    rw [ht]
    exact add_neg_of_nonpos_of_neg hf (mul_neg_of_neg_of_pos hc h0)

end
end JointSlope
