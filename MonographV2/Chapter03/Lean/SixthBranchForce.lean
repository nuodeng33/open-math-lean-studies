import Mathlib.RingTheory.Valuation.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Both valuation cutoffs. The first is forced by the homogeneous
equations with labels zero. On its closed side the common face controls
the six coordinates that change weight. No integral assumption on u is
part of this argument. -/
namespace MF25.ReflectionSixthPacket.Lift
noncomputable section
set_option maxHeartbeats 490000
set_option maxRecDepth 9000

variable {E R K Γ : Type} [Field E] [CommRing R]
    [Field K] [LinearOrderedCommGroupWithZero Γ]
    {ν : Valuation E Γ} {φ : R →+* E} {f : R →+* K}

structure Reduction (ν : Valuation E Γ) (φ : R →+* E) (f : R →+* K) : Prop where
  integral : ∀ r, ν (φ r)≤1
  lifts : ∀ z, ν z≤1 → ∃ r, φ r=z
  kernel : ∀ r, ν (φ r)<1 ↔ f r=0
  injective : Function.Injective φ

namespace Reduction
variable (red : Reduction ν φ f)
include red
theorem value_one {r : R} (hr : f r≠0) : ν (φ r)=1 :=
  (red.integral r).antisymm (le_of_not_gt fun lt => hr ((red.kernel r).mp lt))

theorem reflect (r : R) (hr : f r≠0) : IsUnit r := by
  have h := red.value_one hr
  have hn : φ r ≠ 0 := by intro e;rw [e,map_zero] at h;exact zero_ne_one h
  obtain ⟨s,hs⟩ := red.lifts (φ r)⁻¹ (by rw [map_inv₀,h,inv_one])
  exact isUnit_iff_exists_inv.mpr ⟨s,red.injective (by rw [map_mul,hs,mul_inv_cancel₀ hn,map_one])⟩

variable {n : ℕ}

def Represents (φ : R →+* E) (w : Fin n → ℕ) (x : Fin n → E) (s : E)
    (u : Fin n → R) := ∀ i, x i=s^(w i)*φ (u i)

theorem divide_out (w : Fin n → ℕ) (x : Fin n → E) (s : E) (hs : s≠0)
    (bound : ∀ i, ν (x i) ≤ ν s ^ w i) :
    ∃ u : Fin n → R, Represents φ w x s u := by
  have one (i : Fin n) : ν (x i/s^w i) ≤ 1 := by
    rw [map_div₀,map_pow,div_le_one₀ (pow_pos (ν.pos_iff.mpr hs) _)]
    exact bound i
  choose u hu using fun i => red.lifts _ (one i)
  exact ⟨u,fun i => by rw [hu,mul_div_cancel₀ _ (pow_ne_zero _ hs)]⟩

/-- If a scale larger than Z occurred, its maximal normalized coordinate
would be a unit. Excluding such a residue forces the Z-bound itself. -/
theorem force [IsAlgClosed E] (w : Fin n → ℕ) (positive : ∀ i, 0<w i)
    (x : Fin n → E) (small : ∀ i, ν (x i)<1) (Z : E) (nz : Z≠0)
    (exclude : ∀ s : E, ν Z < ν s → ν s < 1 → ∀ u : Fin n → R,
      Represents φ w x s u → ∀ i, f (u i)=0) :
    ∃ u : Fin n → R, Represents φ w x Z u := by
  classical
  apply red.divide_out w x Z nz
  intro i
  choose root power using fun j => IsAlgClosed.exists_pow_nat_eq (x j) (positive j)
  let _ : Nonempty (Fin n) := ⟨i⟩
  obtain ⟨j,_,maximal⟩ := Finset.exists_max_image Finset.univ (fun m => ν (root m))
    Finset.univ_nonempty
  have bound (m : Fin n) : ν (x m) ≤ ν (root j)^w m := by
    rw [←power m,map_pow]
    exact pow_le_pow_left₀ zero_le (maximal _ (Finset.mem_univ m)) _
  by_contra! beyond
  have large : ν Z < ν (root j) := by
    by_contra! le
    exact beyond.not_ge ((bound i).trans (pow_le_pow_left₀ zero_le le _))
  have little : ν (root j)<1 := by
    by_contra! le
    have b := one_le_pow₀ (n:=w j) le
    rw [←map_pow,power] at b
    exact (small j).not_ge b
  have pos : 0 < ν (root j) := zero_le.trans_lt large
  have hn : root j≠0 := by intro e;rw [e,map_zero] at pos;exact lt_irrefl _ pos
  obtain ⟨u,hu⟩ := red.divide_out w x (root j) hn bound
  have lt := (red.kernel _).mpr (exclude _ large little u hu j)
  have absurd := mul_lt_mul_of_pos_left lt (pow_pos pos (w j))
  rw [mul_one,←map_pow,←map_mul,←hu j,power] at absurd
  exact lt_irrefl _ absurd


end Reduction

#print axioms Reduction.value_one
#print axioms Reduction.reflect
#print axioms Reduction.divide_out
#print axioms Reduction.force
end
end MF25.ReflectionSixthPacket.Lift
