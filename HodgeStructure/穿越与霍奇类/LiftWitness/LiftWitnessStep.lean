import LiftWitnessBorder

namespace LiftWitness

variable {H : ℕ → Type*} [∀ i, AddCommGroup (H i)]

def Compatible (x : ℕ → Coeffs H) : Prop :=
  (∀ l, level l (x l)) ∧ ∀ l m, l ≤ m → cut l (x m) = x l

theorem tower_flat {x : ℕ → Coeffs H} (hx : Compatible x) (l : ℕ) : Flat (x l) := by
  rw [← hx.2 l (2*l) (by omega)]
  exact silent (by omega) _ (hx.1 _)

def storeAt (a : ℕ → H 0) : Coeffs H :=
  fun r w => if e : r = 0 then (e.symm ▸ a (w-1)) else 0

def series (a : ℕ → H 0) (l : ℕ) : Coeffs H := cut l (storeAt a)

theorem series_value (a : ℕ → H 0) (l w : ℕ) :
    series a l 0 w = if 0 < w ∧ w < l then a (w-1) else 0 := by
  simp [series,cut,at_zero,storeAt]

theorem series_high (a : ℕ → H 0) (l : ℕ) : Flat (series a l) := by
  intro r hr w
  simp [series,cut,storeAt,Nat.ne_of_gt hr]

theorem compatible_series (a : ℕ → H 0) : Compatible (series a) := by
  refine ⟨fun l => proper _ _,?_⟩
  intro l m hl
  funext r w
  by_cases h : r = 0
  · subst r
    by_cases hc : 0 < w ∧ w < l
    · have hm : 0 < w ∧ w < m := ⟨hc.1,lt_of_lt_of_le hc.2 hl⟩
      simp [cut,at_zero,series_value,hc,hm]
    · simp [cut,at_zero,series_value,hc]
  · simp [series,cut,storeAt,h]

end LiftWitness
