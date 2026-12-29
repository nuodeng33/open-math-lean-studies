import PencilFinite
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.LinearAlgebra.Dual.Defs

open Function Module PowerSeries
noncomputable section
namespace PencilRows

variable {K : Type*} [Field K] [CharZero K] {V : Type*} [AddCommGroup V] [Module K V]
  (D : Rule K V Unit) (E : Dual K V)

/-- A horizontal initial evaluation satisfies the row differential equation. -/
def Evolves (F : V → PowerSeries K) : Prop :=
  (∀ v, constantCoeff (F v) = E v) ∧ ∀ v, derivative (F v) = F (D.act () v)

def expand (v : V) : PowerSeries K :=
  PowerSeries.mk fun m => E ((D.act ())^[m] v) / (m.factorial : K)

theorem horizontal : Evolves D E (expand D E) := by
  constructor
  · intro v
    simp [expand]
  · intro v
    apply PowerSeries.ext
    intro m
    have hn : (↑m+1 : K) ≠ 0 := by
      rw [← Nat.cast_succ]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    rw [coeff_derivative,expand,coeff_mk,expand,coeff_mk,
      iterate_succ_apply,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,
      mul_comm (↑m+1 : K),div_mul_eq_div_div,div_mul_cancel₀ _ hn]

theorem unique {F G : V → PowerSeries K} (h : Evolves D E F)
    (g : Evolves D E G) : F = G := by
  funext v
  ext n
  induction n generalizing v with
  | zero =>
    rw [coeff_zero_eq_constantCoeff,h.1,g.1]
  | succ m ih =>
    have ha := ih (D.act () v)
    rw [← h.2,← g.2,coeff_derivative,coeff_derivative] at ha
    have hn : (↑m+1 : K) ≠ 0 := by
      rw [← Nat.cast_succ]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    exact mul_right_cancel₀ hn ha

theorem reading {F : V → PowerSeries K} (h : Evolves D E F) (v : V) (m : ℕ) :
    coeff m (F v) = 0 ↔ E ((D.act ())^[m] v) = 0 := by
  have hn : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [unique D E h (horizontal D E),expand,coeff_mk]
  exact div_eq_zero_iff.trans (or_iff_left hn)

omit [CharZero K] in
theorem length_eq (v : V) (w : List Unit) : travel D w v = (D.act ())^[w.length] v := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [travel,ih,List.length_cons,iterate_succ_apply']

theorem finite_iff [FiniteDimensional K V] (S : Set V)
    {F : V → PowerSeries K} (h : Evolves D E F) :
    (∀ v ∈ S, F v = 0) ↔
      ∀ v ∈ S, ∀ n ≤ budget (K := K) S, coeff n (F v) = 0 := by
  constructor
  · intro hf v hv n _
    rw [hf v hv,map_zero]
  intro hf
  have hw : ∀ w : List Unit, ∀ v ∈ S, E (travel D w v) = 0 := by
    apply (walks D S E).mpr
    intro w hw v hv
    rw [length_eq]
    exact (reading _ _ h v _).mp (hf v hv _ hw)
  intro v hv
  ext n
  rw [map_zero,reading D E h]
  simpa only [length_eq, List.length_replicate] using hw (List.replicate n ()) v hv

end PencilRows
end