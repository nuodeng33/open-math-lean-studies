/-!
A direct parity character on rational symbols, with no fixed degree bound.
A marked fraction has denominator dividing some power of 3 after reduction.
The value on zero will never be needed for the actual nonzero letters.
-/

namespace DegreeLift

def Prime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ m : Nat, m ∣ p → m = 1 ∨ m = p

def Marked (d a : Nat) : Prop := ∃ m : Nat, d ∣ 3 ^ m * a

theorem mark_scale {d a c : Nat} (hc : 0 < c) :
    Marked (c*d) (c*a) ↔ Marked d a := by
  unfold Marked
  apply exists_congr
  intro m
  rw [Nat.mul_left_comm (3 ^ m), Nat.mul_dvd_mul_iff_left hc]

theorem mark_mod (d a : Nat) : Marked d (a % d) ↔ Marked d a := by
  unfold Marked
  apply exists_congr
  intro m
  rw [Nat.dvd_iff_mod_eq_zero, Nat.mul_mod_mod, Nat.dvd_iff_mod_eq_zero]

theorem mark_unit {d t : Nat} (a : Nat) (ht : d.Coprime t) :
    Marked d (t * a) ↔ Marked d a := by
  unfold Marked
  apply exists_congr
  intro m
  rw [Nat.mul_left_comm]
  exact ⟨ht.dvd_of_dvd_mul_left, fun h => Nat.dvd_mul_left_of_dvd h _⟩

theorem mark_neg {d a : Nat} (ha : a ≤ d) :
    Marked d (d-a) ↔ Marked d a := by
  unfold Marked
  apply exists_congr
  intro m
  rw [Nat.mul_sub]
  exact Nat.dvd_sub_iff_right (Nat.mul_le_mul_left _ ha) (Nat.dvd_mul_left _ _)

theorem mark_half {k : Nat} (hk : 0 < k) : ¬Marked (2*k) k := by
  rw [Nat.mul_comm 2 k]
  have hn : ¬Marked 2 1 := by
    rintro ⟨m,h⟩
    have hh : Nat.Coprime 2 3 := by decide
    have := (hh.pow_right m).dvd_of_dvd_mul_left h
    omega
  simpa only [Nat.mul_one] using mt (mark_scale (d := 2) (a := 1) hk).mp hn

theorem prime_coprime_three {p : Nat} (hp : Prime p) (hne : p ≠ 3) :
    Nat.Coprime p 3 := by
  have h := hp.2 _ (Nat.gcd_dvd_left p 3)
  have hh := Nat.gcd_dvd_right p 3
  have h3 : Prime 3 := by
    constructor
    · decide
    intro m h
    have := Nat.le_of_dvd (by decide : 0 < 3) h
    have h2 : ¬(2 ∣ 3) := by decide
    rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 by omega) with rfl|h|rfl|h <;> simp_all
  exact h.elim (fun v => v) (by
    intro hv
    rw [hv] at hh
    have := h3.2 _ hh
    have := hp.1
    unfold Nat.Coprime
    omega)

private theorem lift_three {p r : Nat} (hc : p.Coprime 3) (hr : r < p) :
    ∃ j : Nat, j < p ∧ ∃ k, 3*j = r + p*k := by
  have hnp : ¬3 ∣ p := by
    intro h
    have h1 := Nat.dvd_gcd h (Nat.dvd_refl 3)
    rw [hc.gcd_eq_one] at h1
    omega
  by_cases h : 3 ∣ r
  · obtain ⟨q,rfl⟩ := h
    exact ⟨q, by omega, 0, by simp⟩
  by_cases h' : 3 ∣ r + p
  · obtain ⟨q,hq⟩ := h'
    exact ⟨q, by omega, 1, by omega⟩
  have hm : 3 ∣ r + 2*p := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod]
    have he : p % 3 = 1 ∨ p % 3 = 2 := by omega
    have hf : r % 3 = 1 ∨ r % 3 = 2 := by omega
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod] at h'
    rcases he with h1|h1 <;> rcases hf with h2|h2 <;> simp_all
  obtain ⟨q,hq⟩ := hm
  exact ⟨q, by omega, 2, by omega⟩

private theorem root_exists {p : Nat} (hp : 0 < p) (hc : p.Coprime 3)
    (q m : Nat) : ∃ j : Nat, j < p ∧ p ∣ q + 3 ^ m * j := by
  induction m with
  | zero =>
    by_cases h : q % p = 0
    · exact ⟨0, hp, by simpa [Nat.dvd_iff_mod_eq_zero]⟩
    refine ⟨p - q % p, by omega, ?_⟩
    have hq := Nat.mod_add_div q p
    have hm := Nat.mod_lt q hp
    exact ⟨q / p + 1, by rw [Nat.pow_zero, Nat.one_mul, Nat.mul_add, Nat.mul_one]; omega⟩

  | succ m ih =>
    obtain ⟨r,hr,ht⟩ := ih
    obtain ⟨j,hj,k,hk⟩ := lift_three hc hr
    refine ⟨j,hj,?_⟩
    rw [Nat.pow_succ, Nat.mul_assoc, hk, Nat.mul_add, ← Nat.add_assoc]
    exact Nat.dvd_add ht (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right _ _) _)

private theorem root_eq_of_le {p q m i j : Nat} (hc : p.Coprime 3)
    (hi : p ∣ q + 3 ^ m * i) (hj : p ∣ q + 3 ^ m * j) (hle : i ≤ j)
    (hb : j < p) : i = j := by
  have ht := Nat.dvd_sub hj hi
  rw [Nat.add_sub_add_left, ← Nat.mul_sub] at ht
  have hh := (hc.pow_right m).dvd_of_dvd_mul_left ht
  have he : j - i = 0 := by
    apply Classical.byContradiction
    intro hp
    have := Nat.le_of_dvd (by omega : 0 < j - i) hh
    omega
  omega

private theorem root_unique {p q m i j : Nat} (hc : p.Coprime 3)
    (hi : p ∣ q + 3 ^ m * i) (hj : p ∣ q + 3 ^ m * j)
    (ib : i < p) (jb : j < p) : i = j := by
  rcases Nat.le_total i j with hi'|hj'
  · exact root_eq_of_le hc hi hj hi' jb
  · exact (root_eq_of_le hc hj hi hj' ib).symm

theorem mark_pow (d a m : Nat) : Marked d (3^m*a) ↔ Marked d a := by
  constructor
  · rintro ⟨t,h⟩
    exact ⟨t+m, by rw [Nat.pow_add, Nat.mul_assoc]; exact h⟩
  · rintro ⟨t,h⟩
    exact ⟨t, by rw [Nat.mul_left_comm]; exact Nat.dvd_mul_left_of_dvd h _⟩

theorem mark_root {p k i q m : Nat} (hk : 0 < k) (hi : 3^m*i = k*q) (j : Nat) :
    Marked (p*k) (i+j*k) ↔ Marked p (q+3^m*j) := by
  rw [← mark_pow (p*k) (i+j*k) m, Nat.mul_add, hi, ← Nat.mul_assoc,
      Nat.mul_comm (3 ^ m * j), ← Nat.mul_add, Nat.mul_comm p k, mark_scale hk]

theorem mark_origin {p k i j : Nat} (h : Marked (p*k) (i+j*k)) :
    Marked k i := by
  obtain ⟨m,h⟩ := h
  have h' := Nat.dvd_trans (Nat.dvd_mul_left k p) h
  rw [Nat.mul_add, Nat.dvd_add_left
    (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left k j) (3^m))] at h'
  exact ⟨m,h'⟩

theorem marked_triple {k i : Nat} (hk : 0 < k) (hi : Marked k i) (j : Nat) :
    Marked (3*k) (i+j*k) := by
  obtain ⟨m,q,hq⟩ := hi
  exact (mark_root hk hq j).mpr ⟨1, Nat.dvd_mul_right _ _⟩

theorem marked_unique {k i p : Nat} (hk : 0 < k) (hi : Marked k i)
    (hp : Prime p) (hne : p ≠ 3) :
    ∃ r, r < p ∧ ∀ j, j < p → (Marked (p*k) (i+j*k) ↔ j = r) := by
  obtain ⟨m,q,hq⟩ := hi
  have hc := prime_coprime_three hp hne
  obtain ⟨r,hr,hrr⟩ := root_exists (Nat.lt_of_lt_of_le (by decide : 0<2) hp.1) hc q m
  refine ⟨r,hr,?_⟩
  intro j hj
  rw [mark_root hk hq]
  constructor
  · rintro ⟨a,ha⟩
    exact root_unique hc ((hc.pow_right a).dvd_of_dvd_mul_left ha) hrr hj hr
  · rintro rfl
    exact ⟨0, by simpa⟩

end DegreeLift
