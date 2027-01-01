import TenGrid

namespace FermatSigns

def mark (f : Nat → Int) (i : Nat) : Bool := decide (0 < f i)

def occupied (f : Nat → Int) (i : Nat) : Nat := if f i=0 then 0 else 1

theorem mark_anti (f : Nat → Int) (n : Nat) (anti : ∀ i, f (i+n) = -f i)
    (full : ∀ i, f i ≠ 0) : ∀ i, mark f (i+n) = !(mark f i) := by
  intro i
  apply Bool.eq_iff_iff.mpr
  have := full i
  simp only [mark, anti, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  omega

theorem signs_change (f g : Nat → Int) (p : ∀ i, f (i+1) - f i = 2*g i)
    (b : Nat) : mass (change (mark f)) b ≤ mass (occupied g) b := by
  induction b with
  | zero => simp [mass]
  | succ n ih =>
    have d := p n
    have step : change (mark f) n ≤ occupied g n := by
      by_cases h : g n=0
      · have : f (n+1) = f n := by omega
        simp [change,mark,this]
      · simp [occupied,h,change]
        split <;> omega
    rw [mass, mass]
    omega

theorem eliminate_seventeen (f g : Nat → Int)
    (anti : ∀ i, f (i+8) = -f i)
    (full : ∀ i, f i ≠ 0)
    (p : ∀ i, f (i+1) - f i = 2*g i)
    (t : 4 ≤ mass (spanTwo (mark f)) 8)
    (small : mass (occupied g) 8 ≤ 2) : False := by
  exact no_short_circle (mark f) (mark_anti f 8 anti full) t
    (Nat.le_trans (signs_change f g p 8) small)

theorem uniform (f : Nat → Int) (n : Nat)
    (anti : ∀ i, f (i+n) = -f i)
    (flat : ∀ i, f (i+1) = f i) : ∀ i, f i = 0 := by
  have h : ∀ i, f i = f 0 := by
    intro i
    induction i with
    | zero => rfl
    | succ a ih => exact (flat a).trans ih
  intro i
  have := anti i
  rw [h (i+n),h i] at this
  rw [h i]
  omega

end FermatSigns
