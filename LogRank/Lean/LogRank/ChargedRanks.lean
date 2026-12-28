module

public import LogRank.MeasuredThreshold
public import LogRank.JetRankRoom
public import LogRank.JetRankAdvance

/-! Restrict the sets by the actual span of the tests, irrespective of later dimensions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Rounds

open Finset Matrix Real Filter
variable {I X Y Z L : Type} {b n k d t m c r j : ℕ}

open Jet Compression
open scoped Classical
variable {V V' : Type} [Fintype Z] [Fintype I] [Fintype V] [Fintype V']
    {z : X → Z → ℝ} {z' : X → V → ℝ} {z'' : X → V' → ℝ}
    {T U : X → Finset Y}


open Moment
variable {s a : ℕ}

def spanBound (P : X → Y → Matrix (Key Z d) I ℝ) (r : ℕ) : Prop :=
  ∀ x, listRank (fun y => flat (P x y)) ≤ r

theorem spanBound.next {P : X → Y → Matrix (Key Z d) I ℝ}
    (h : spanBound P r) (z : X → Z → ℝ) (R : X → Square.Op Z d) (b : ℕ) :
    spanBound (residual z R b P) r := by
  intro x
  exact (listRank_residual (P x) (J Z d) (E (d := d) (widen z R (liftSize b)) x)
    (fun _ => ((2:ℝ)^d)⁻¹)).trans (h x)

theorem enough_tests (hb : 2^limit s ≤ b) (ha : a ≤ s) (hr : r ≤ b^a) :
    RankRoom (r^2+r) (b^16) := by
  have hp := room_base hb
  have hh : b ≤ b^16 := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < b) (by decide : 1 ≤ 16)
  exact rankRoom_quadratic (by omega) (hr.trans (Nat.pow_le_pow_left hh _))
    ((small_power hb ha).trans hh)

variable {P : X → Y → Matrix (Key Z d) I ℝ}

theorem rank_lists (hb : 2^limit s ≤ b) (ha : a ≤ s) (hr : r ≤ b^a)
    (hp : spanBound P (r^2+r)) (ht : ∀ x, (T x).Nonempty)
    (hu : ∀ x y, Angle.mass (P x y) ≤ 1) (he : ∀ x y, E (d := d) z x * P x y = 0) :
    ∃ R : X → Square.Op Z d, (∀ x, Angle.mass (R x) ≤ 1) ∧
      ∃ U, Counts b 1 T U ∧ GoodOn z R b P U := by
  obtain ⟨R,hR,U,hU⟩ := advance_rank z T P (enough_tests hb ha hr) hp ht hu he
  refine ⟨R,hR,U,fun x => ?_,fun x y hy => (hU x).2.2.2 y hy⟩
  obtain ⟨hs,hne,hcost,_⟩ := hU x
  refine ⟨hs,hne,hcost.trans ?_⟩
  rw [Nat.cast_one,one_mul]
  exact rank_charge hb ha hr

end LogRank.Rounds
