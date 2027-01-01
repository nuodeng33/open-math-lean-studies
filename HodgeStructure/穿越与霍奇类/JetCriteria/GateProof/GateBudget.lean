import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/- Prefix capacities. A positive grade s has room cap s - cap (s-1). -/
namespace Gate

def spend (c : ℕ → ℕ) (s j : ℕ) : ℕ :=
  if s ≤ j then c j - 1 else c j

def room (c : ℕ → ℕ) (s : ℕ) : Prop :=
  0 < s ∧ c (s-1) < c s

theorem spendMono {c : ℕ → ℕ} (hc : Monotone c) {s : ℕ} (hs : room c s) :
    Monotone (spend c s) := by
  intro i j hij
  have h := hc hij
  obtain ⟨_,hs⟩ := hs
  unfold spend
  by_cases hi : s ≤ i
  · rw [ite_eq_left hi,ite_eq_left (hi.trans hij)]
    omega
  rw [ite_eq_right hi]
  by_cases hj : s ≤ j
  · rw [ite_eq_left hj]
    have := hc (show i ≤ s-1 by omega)
    have := hc hj
    omega
  rw [ite_eq_right hj]
  exact h

theorem first {c : ℕ → ℕ} (hc : Monotone c) {b a : ℕ}
    (hb : 0 < b) (h : c (b-1) < c a) :
    ∃ s, b ≤ s ∧ s ≤ a ∧ room c s ∧
       ∀ i, i < s → c (min i (b-1)) = c i := by
  classical
  have hit : ∃ j, c (b-1) < c j := ⟨a,h⟩
  let s := Nat.find hit
  have hsb : c (b-1) < c s := Nat.find_spec hit
  have hbs : b ≤ s := by
    by_contra hbad
    exact hsb.not_ge (hc (by omega))
  have hs : ∀ i, i < s → c i ≤ c (b-1) := by
    intro i hi
    exact le_of_not_gt (Nat.find_min hit hi)
  refine ⟨s,hbs,Nat.find_min' hit h,⟨by omega,lt_of_le_of_lt (hs (s-1) (by omega)) hsb⟩,?_⟩
  intro i hi
  rcases le_total i (b-1) with h | h
  · rw [min_eq_left h]
  rw [min_eq_right h]
  exact le_antisymm (hc h) (hs i hi)

theorem refill {c : ℕ → ℕ} (hc : Monotone c) {s : ℕ} (hs : room c s)
    {l r u v : ℕ} (hlr : l ≤ r)
    (ha : u ≤ v + if l < s ∧ s ≤ r then 1 else 0)
    (hv : v + spend c s l ≤ spend c s r) :
    u + c l ≤ c r := by
  obtain ⟨_,hh⟩ := hs
  unfold spend at hv
  by_cases h : s ≤ r
  · have := hc h
    by_cases d : s ≤ l
    · have := hc d
      rw [ite_eq_left h,ite_eq_left d] at hv
      rw [ite_eq_right (by omega)] at ha
      omega
    rw [ite_eq_left h,ite_eq_right d] at hv
    rw [ite_eq_left (by omega)] at ha
    omega
  rw [ite_eq_right h,ite_eq_right (by omega)] at hv
  rw [ite_eq_right (by omega)] at ha
  omega

end Gate
