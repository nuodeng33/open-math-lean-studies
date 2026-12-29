module

public import LogRank.MotionDense

/-! Averaging the two-step route through a public shift loses just a factor of two. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Motion

open Finset Matrix Compression Moment Periods
open scoped Classical
variable {X Y Z Q : Type} {n k p q t h L d b c u m e r : ℕ}

variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I] {χ : I → G → ℝ}
  {K H : AddSubgroup G} {B S U : Finset G}

variable {g : X → Y → Bool} {ρ : G → Y → Y}

open LogRankConjecture
variable [Fintype X]
def fee (g : X → Y → Bool) (ρ : G → Y → Y) (s : G) :=
  detCommComplexity (Translates.change (ρ s) g)

omit [Fintype G] in
theorem subadditive (ha : Acts ρ) (g : X → Y → Bool) (s t : G) :
    fee g ρ (s+t) ≤ fee g ρ s + fee g ρ t :=
  Computes.cost_le (Cheap.join ha (t := s) (s := t) (g := g)
    (computes_min _) (computes_min _))

theorem triangle (ha : Acts ρ) (h : (∑ t, fee g ρ t) ≤ Fintype.card G * c) (s : G) :
    fee g ρ s ≤ 2*c := by
  have he (t : G) : fee g ρ s ≤ fee g ρ (s-t) + fee g ρ t := by
    simpa only [sub_add_cancel] using subadditive ha g (s-t) t
  have ht := sum_le_sum (s := univ) (fun t _ => he t)
  have hs : (∑ t, fee g ρ (s-t)) = ∑ t, fee g ρ t :=
    Equiv.sum_comp (Equiv.subLeft s) (fee g ρ)
  rw [sum_add_distrib,hs,sum_const,card_univ,smul_eq_mul] at ht
  exact Nat.le_of_mul_le_mul_left ((ht.trans (Nat.add_le_add h h)).trans_eq
    (by rw [two_mul,mul_add])) Fintype.card_pos

theorem mean_private [Fintype Y] [Nonempty I] (hG : Spread.Binary G) (hχ : Signs χ)
    (ha : Acts ρ) (hf : (∑ t, fee g ρ t) ≤ Fintype.card G * c)
    (hr : (bitMatrix g).rank ≤ r) :
    Computes (moveBit g ρ) (privateBits (height r) (2*c)) :=
  private_action hG hχ ha (fun t => (computes_min _).weaken (triangle ha hf t)) hr

theorem mean_full (f : X → G → Bool) [Nonempty I] (hG : Spread.Binary G) (hχ : Signs χ)
    (hf : (∑ t : G, detCommComplexity (Translates.change (t+·) f)) ≤ Fintype.card G * c) :
    detCommComplexity f ≤ Periods.charge (height (commMatrix f).rank) (2*c) := by
  have ha : Acts (fun t : G => (t+·)) :=
    ⟨zero_add,fun t s y => add_assoc t s y⟩
  exact (Fast.compute hG hχ (f := f) (c := 2*c)
    (fun t => (computes_min _).weaken (triangle (g := f) ha hf t)) le_rfl).cost_le

end LogRank.Motion
