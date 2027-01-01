import HodgeWindowPair
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

namespace HodgeWindow

variable {I : Type*}
abbrev Grid (ι : Type*) := ι → ℤ
abbrev Motion (ι : Type*) := AddMonoid.End (Grid ι)

def third (T : Motion I) : Prop := ∀ x, ∃ y : Grid I, T x = x + (3 : ℕ) • y

theorem app_mul (S T : Motion I) (x : Grid I) : (S * T) x = S (T x) := rfl

theorem move (T : Motion I) (m : ℕ) (x : Grid I) :
    (T^m) x = T^[m] x := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ', app_mul, ih, Function.iterate_succ_apply']

theorem raised {T : Motion I} (h : third T) (m : ℕ) : third (T^m) := by
  intro x
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨y,hy⟩ := ih
    obtain ⟨z,hz⟩ := h ((T^m) x)
    exact ⟨y+z, by rw [pow_succ', app_mul, hz, hy, add_assoc, smul_add]⟩

def tally (T : Motion I) : ℕ → Motion I
  | 0 => 0
  | m+1 => tally T m + T^m

end HodgeWindow
