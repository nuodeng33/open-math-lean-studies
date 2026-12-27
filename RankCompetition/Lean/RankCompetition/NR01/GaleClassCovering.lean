module

public import RankCompetition.NR01.GaleClassMove

/-!
# Validated bit coverage gives a covering roster
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale

namespace Classify

open Bits

variable {s : Label → Bool} {t : Label → ℝ} {m d : ℕ}

theorem bit_covered {x y i : ℕ} (h : x &&& y = x) (hb : x.testBit i = true) :
    y.testBit i = true := by
  have hh := congrArg (fun w : ℕ => w.testBit i) h
  simp only [Nat.testBit_and,hb,Bool.true_and] at hh
  exact hh

theorem covers_of_mask (hm : m < 256) (hd : d < 256)
    (hc : SameColors s m) (he : SameTies t d) (z : Roster) (r : ℕ) (hr : r < 18)
    (hp : aligned m z.sign r = true) (hx : choices m d &&& inventory r z = choices m d) :
    Covers s t z (perm r) := by
  constructor
  · intro U hU
    obtain ⟨i,_,hi,hbit⟩ := marked_spoke hm hd hc he hU
    rw [← hi]
    exact listed (z := z) (i := i) (d := r) (bit_covered hx hbit)
  intro X Y h
  exact carry_cut (perm r) (relation hc hr (z := z) hp) h

theorem select {x a z r : ℕ} {w : Roster}
    (h : (decide (x%1023 < 25) || (decide (a < 32) && aligned z w.sign r &&
      ((x &&& inventory r w) == x))) = true)
    (hl : 25 ≤ x%1023) :
    a < 32 ∧ aligned z w.sign r = true ∧ x &&& inventory r w = x := by
  simp only [Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨hi,hj⟩,hk⟩ := h.resolve_left (not_lt.mpr hl)
  exact ⟨hi,hj,hk⟩

theorem covering (hm : m < 256) (hd : d < 256)
    (hc : SameColors s m) (he : SameTies t d)
    (ha : accept m d = true) (hl : 25 ≤ choices m d % 1023) :
    ∃ j < 32, ∃ π, Covers s t (catalogue j) π := by
  let a := hint m (choices m d)
  have h := select (x := choices m d) (a := a/18) (r := a%18)
    (z := m) (w := catalogue (a/18)) ha hl
  exact ⟨a/18,h.1,perm (a%18),
    covers_of_mask hm hd hc he _ _ (Nat.mod_lt _ (by decide)) h.2.1 h.2.2⟩


end Classify

end RankCompetition.NR01.Gale
