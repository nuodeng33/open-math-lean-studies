import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.ModEq

/-! One pair of opposite characters. Indices distinguish different isogeny classes. -/
namespace Binary
variable {I : Type*} [Fintype I] {u v : I → ℕ} {q : ℕ}

def valid (q : ℕ) (u v : I → ℕ) : Prop :=
  (∀ i, u i ≡ v i [MOD q]) ∧ (∑ i, u i) = ∑ i, v i

def excess (q : ℕ) (u v : I → ℕ) (i : I) : ℕ := (u i - v i) / q

theorem shared (h : valid q u v) : valid q v u :=
  ⟨fun i => (h.1 i).symm,h.2.symm⟩

theorem count_at (h : valid q u v) (i : I) :
    u i = min (u i) (v i) + q * excess q u v i := by
  unfold excess
  rcases le_total (u i) (v i) with h'|h'
  · rw [min_eq_left h',Nat.sub_eq_zero_of_le h',Nat.zero_div,Nat.mul_zero,Nat.add_zero]
  · have hd := (Nat.modEq_iff_dvd' h').mp (h.1 i).symm
    rw [min_eq_right h',Nat.mul_div_cancel' hd]
    omega

theorem count_all (h : valid q u v) :
    ∑ i, u i = (∑ i, min (u i) (v i)) + q * (∑ i, excess q u v i) := by
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => count_at h i

theorem equal_volumes (hq : 0 < q) (h : valid q u v) :
    ∑ i, excess q u v i = ∑ i, excess q v u i := by
  have e := h.2
  rw [count_all h,count_all (shared h)] at e
  have hm : (∑ i, min (u i) (v i)) = ∑ i, min (v i) (u i) :=
    Finset.sum_congr rfl fun _ _ => min_comm ..
  rw [hm] at e
  exact Nat.mul_left_cancel hq (Nat.add_left_cancel e)

abbrev UnitsOf (r : I → ℕ) := Σ i, Fin (r i)

theorem volume_matching (hq : 0 < q) (h : valid q u v) :
    Nonempty (UnitsOf (excess q u v) ≃ UnitsOf (excess q v u)) := by
  refine ⟨Fintype.equivOfCardEq ?_⟩
  simp only [UnitsOf,Fintype.card_sigma,Fintype.card_fin]
  exact equal_volumes hq h

omit [Fintype I] in
theorem different {x : UnitsOf (excess q u v)} {y : UnitsOf (excess q v u)} :
    x.1 ≠ y.1 := by
  have hx : 0 < excess q u v x.1 := Nat.zero_lt_of_lt x.2.isLt
  have hy : 0 < excess q v u y.1 := Nat.zero_lt_of_lt y.2.isLt
  intro e
  unfold excess at hx hy
  rw [e] at hx
  rcases le_total (u y.1) (v y.1) with h|h
  · rw [Nat.sub_eq_zero_of_le h,Nat.zero_div] at hx
    omega
  · rw [Nat.sub_eq_zero_of_le h,Nat.zero_div] at hy
    omega

end Binary
