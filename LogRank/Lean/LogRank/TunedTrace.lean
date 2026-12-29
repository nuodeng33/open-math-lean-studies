module

public import LogRank.TunedProtocol
public import LogRank.VolumeApprox

/-! Orthogonal projection and clipping let the polynomial iteration start with a square root of the true rank on every restriction. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Tuned

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Jet Rounds Compression
variable {s j a z N l p v : ℕ} {f : X → Y → Bool}
set_option exponentiation.threshold 10000

open Volume Real Subtable Angle
variable [Fintype X] [Fintype Y]

theorem trace (hr : (commMatrix f).rank ≤ r) :
    nuclear (Paths.signed f) ≤ areaRoot X Y * √((r:ℝ)+1) := by
  have he : ∀ i j, |Paths.signed f i j| ≤ 1 := by
    intro i j
    cases h : f i j <;> simp [Paths.signed,h]
  have h := rank_mass _ ((Paths.signed_rank f).trans (Nat.add_le_add_right hr 1))
  rw [Nat.cast_add,Nat.cast_one] at h
  rw [mul_comm (areaRoot _ _)]
  exact h.trans (mul_le_mul_of_nonneg_left (by simpa using entry he zero_le_one) (sqrt_nonneg _))

omit [Fintype X] in
theorem pieces (hr : (commMatrix f).rank ≤ r) (h : Blend.Room p k v b)
    (hb : r+1 ≤ b^p) (ha : 2*√((r:ℝ)+1) ≤ (b:ℝ)^k) :
    Volume.Each f (1+b^3250+1) := by
  intro I J _ _ _ _ l e
  let g := fun i j => f (l i) (e j)
  have hh : (commMatrix g).rank ≤ r := (rank_pullInputs f l e).trans hr
  obtain ⟨U,V,hu,hv,hp⟩ := Volume.clip (Paths.signed g) (by positivity) (trace hh)
  refine ⟨U,V,1,b^3250,by simpa using hu,by simpa using hv,le_rfl,?_⟩
  apply program h _ (by positivity) ha hp
  exact (Nat.add_le_add_right ((rank_pullInputs g (Subtype.val : U → I)
    (Subtype.val : V → J)).trans hh) 1).trans hb

theorem discrete (hr : (commMatrix f).rank ≤ r) (h : Blend.Room p k v b)
    (hb : r+1 ≤ b^p) (ha : 2*√((r:ℝ)+1) ≤ (b:ℝ)^k) :
    detCommComplexity f ≤ b^3256 := by
  have he := Volume.Each.cost (pieces hr h hb ha) hr
    (show (bitMatrix f).rank ≤ 2^height r+1 from hr.trans ((lt_two_height _).le.trans (by omega)))
  have hh := h.support.big
  have hm : p ≤ b := by have := h.support.two;omega
  have hk := small_rank hh (width_to_cap (by omega : 2 ≤ b) hm (Nat.le_of_succ_le hb))
  have hl : 1+b^3250+1+height r ≤ 2*b^3250 := by
    have := mono_exp hh (by decide : 4 ≤ 3250)
    omega
  have hu : 32*b^3254 ≤ b^3256 := (Nat.mul_le_mul_right _ hh).trans
    ((pow_succ' b 3254).symm.le.trans (mono_exp hh (by decide)))
  have hw := Nat.mul_le_mul (show height r ≤ b^4 by omega) hl
  rw [mul_left_comm (b^4) 2,← pow_add,show (4:ℕ)+3250=3254 by decide] at hw
  have := high hh 3254 (by decide)
  exact he.cost_le.trans (by omega)

end LogRank.Tuned
