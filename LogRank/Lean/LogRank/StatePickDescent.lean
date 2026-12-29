module

public import LogRank.StatePickRun

/-! On every restriction clip to bounded row and column radii at square-root rank cost, and use the covariance selection protocol inside. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.StatePick

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real BinaryGrowth
variable {t c e : ℝ} [Fintype X] [Fintype Y] [Fintype Z]

open Jet Rounds Compression Grade Blend Tuned
variable {s j a u N l p v C : ℕ} {f : X → Y → Bool}
set_option exponentiation.threshold 10000

open Volume Subtable

omit [Fintype X] in
theorem pieces (hr : (commMatrix f).rank ≤ r) (h : Blend.Room p k v b)
    (hb : r+1 ≤ b^p) (ha : 2*√((r:ℝ)+1) ≤ (b:ℝ)^k) :
    Volume.Each f (1+b^2215+1) := by
  intro I J _ _ _ _ l e
  let g := fun i j => f (l i) (e j)
  have hh : (commMatrix g).rank ≤ r := (rank_pullInputs f l e).trans hr
  obtain ⟨U,V,hu,hv,hp⟩ := Volume.clip (Paths.signed g) (by positivity) (trace hh)
  refine ⟨U,V,1,b^2215,by simpa using hu,by simpa using hv,le_rfl,?_⟩
  apply compute h _ (by positivity) ha hp
  exact (Nat.add_le_add_right ((rank_pullInputs g (Subtype.val : U → I)
    (Subtype.val : V → J)).trans hh) 1).trans hb

theorem discrete (hr : (commMatrix f).rank ≤ r) (h : Blend.Room p k v b)
    (hb : r+1 ≤ b^p) (ha : 2*√((r:ℝ)+1) ≤ (b:ℝ)^k) :
    detCommComplexity f ≤ b^2221 := by
  have he := Volume.Each.cost (StatePick.pieces hr h hb ha) hr
    (show (bitMatrix f).rank ≤ 2^height r+1 from hr.trans ((lt_two_height _).le.trans (by omega)))
  have hh := h.support.big
  have hm : p ≤ b := by have := h.support.two;omega
  have hk := small_rank hh (width_to_cap (by omega : 2 ≤ b) hm (Nat.le_of_succ_le hb))
  have hl : 1+b^2215+1+height r ≤ 2*b^2215 := by
    have := mono_exp hh (by decide : 4 ≤ 2215)
    omega
  have hu : 32*b^2219 ≤ b^2221 := (Nat.mul_le_mul_right _ hh).trans
    ((pow_succ' b 2219).symm.le.trans (mono_exp hh (by decide)))
  have hw := Nat.mul_le_mul (show height r ≤ b^4 by omega) hl
  rw [mul_left_comm (b^4) 2,← pow_add,show (4:ℕ)+2215=2219 by decide] at hw
  have := high hh 2219 (by decide)
  exact he.cost_le.trans (by omega)

end LogRank.StatePick
