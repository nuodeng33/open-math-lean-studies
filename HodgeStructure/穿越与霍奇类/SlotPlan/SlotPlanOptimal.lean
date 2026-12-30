import SlotPlanPairs

namespace SlotPlan

def level (rs : List Row) (a : ℤ) := width rs + endpoint rs a

def Cost (rs : List Row) (a n : ℤ) : Prop := Plan rs a (n - width rs)

theorem rounded (rs : List Row) (a : ℤ) :
    value rs a = endpoint rs a +
      2 * max 0 ((tot lo rs - endpoint rs a + 1)/2) := by
  have p := parity rs
  unfold value endpoint floorBound
  omega

theorem formula {rs ss : List Row} {t : ℤ} (h : Pairing rs ss t) (a : ℤ) :
    t + width ss + value ss (a+t) = level rs a +
      2 * max 0 ((tot lo ss - t - endpoint rs a + 1)/2) := by
  rw [rounded]
  have p := (shift h a).1
  have w := (rates h).2.2.2.1
  unfold level
  omega

theorem support_iff {rs ss : List Row} {t a : ℤ} (h : Pairing rs ss t) :
    Cost ss (a+t) (level rs a-t) ↔ tot lo ss ≤ t + endpoint rs a := by
  have m := formula h a
  unfold Cost
  constructor
  · intro z
    have k := minimum z
    omega
  · intro k
    rw [show level rs a-t-width ss = value ss (a+t) by omega]
    exact realized ss (a+t)

theorem improves {rs ss : List Row} {t a : ℤ} (h : Pairing rs ss t) :
    t + width ss + value ss (a+t) ≤ width rs + value rs a := by
  have p := (shift h a).2
  have w := (rates h).2.2.2.1
  omega

theorem saturated {rs ss : List Row} {t : ℤ} (h : Pairing rs ss t)
    (free : ∀ r ∈ ss, r.u = 0 ∨ r.v = 0) (a : ℤ) :
    Cost ss (a+t) (level rs a-t) ∧
    ∀ n, Cost ss (a+t) n → level rs a ≤ t+n := by
  have p := (shift h a).1
  have w := (rates h).2.2.2.1
  have v := match_level (a:=a+t) free
  unfold Cost level
  constructor
  · rw [show width rs + endpoint rs a-t-width ss = value ss (a+t) by omega]
    exact realized ss (a+t)
  · intro n z
    have k := minimum z
    omega

end SlotPlan
