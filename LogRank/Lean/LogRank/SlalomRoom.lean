module

public import LogRank.SlalomMass

/-! The asymmetric stage sizes are determined by the two exponents. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Slalom

open Finset Matrix Jet Moment Compression
open scoped Classical

variable {H L Z Y : Type} [Fintype H] [Fintype L] [Fintype Z]
    {Q : Matrix Z (H × L) ℝ} {V : Finset Y}
    {d t b e k q p j E F : ℕ}

def width (d E : ℕ) := 2 + E * MatchScale.length d
def depth (d F : ℕ) := F * MatchScale.length d + 1

theorem width_le (d E : ℕ) : E * MatchScale.length d ≤ width d E := by
  unfold width
  omega

theorem room_of_powers (h : MatchScale.Room d e b) (ht : t = b^(8*d))
    (he : width d E ^ depth d F ≤ t) :
    Room d b t (width d E) (depth d F) := by
  have hbase : MatchScale.Room d 0 b := by
    refine ⟨h.order, h.base, ?_⟩
    exact (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left (MatchScale.length d) (by omega))).trans h.depth
  have hw : 2 ≤ width d E := by unfold width; omega
  have hh : 0 < depth d F := by unfold depth; omega
  have hwb : width d E ≤ t := (Nat.le_self_pow hh.ne' _).trans he
  have hhb : depth d F ≤ t := by
    exact (Nat.lt_two_pow_self (n := depth d F)).le.trans ((Nat.pow_le_pow_left hw _).trans he)
  have hb := h.large.trans ((Frost.power_ge h).trans_eq ht.symm)
  have hd := h.order
  refine ⟨hbase, ht, by omega, he, ?_⟩
  calc
    _ ≤ (2*t)*t + 4 := Nat.add_le_add_right (Nat.mul_le_mul (by omega) hhb) _
    _ ≤ 16*(t^1)^2 := by nlinarith
    _ ≤ d*(t^d)^2 := Nat.mul_le_mul hd (Nat.pow_le_pow_left
       (Nat.pow_le_pow_right (by omega) (by omega)) _)

end LogRank.Slalom
