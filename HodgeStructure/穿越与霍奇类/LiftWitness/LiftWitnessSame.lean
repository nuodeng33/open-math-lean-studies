import LiftWitnessWeight

namespace LiftWitness

variable {H : ℕ → Type*} [∀ i, AddCommGroup (H i)]

theorem later_zero {l : ℕ} {x : Coeffs H} (hx : level l x) (hs : Flat x) :
    ∃ a, series a l = x := by
  let a : ℕ → H 0 := fun i => x 0 (i+1)
  refine ⟨a,?_⟩
  funext r w
  by_cases hr : r = 0
  · subst r
    rw [series_value]
    by_cases h : 0 < w ∧ w < l
    · rw [ite_eq_left h]
      dsimp [a]
      rw [Nat.sub_add_cancel h.1]
    · rw [ite_eq_right h,hx _ _ (mt (at_zero _ _).mp h)]
  · rw [series_high _ _ _ (Nat.pos_of_ne_zero hr),hs _ (Nat.pos_of_ne_zero hr)]

theorem limit_image (l : ℕ) (x : Coeffs H) :
    (∃ y, Compatible y ∧ y l = x) ↔ level l x ∧ Flat x := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨hy.1 l,tower_flat hy l⟩
  · rintro ⟨hx,hs⟩
    obtain ⟨a,ha⟩ := later_zero hx hs
    exact ⟨_,compatible_series a,ha⟩

theorem reaches (l m : ℕ) (h : l ≤ m) (ht : 2*l ≤ m+1) (x : Coeffs H) :
    (∃ y, level m y ∧ cut l y = x) ↔ (∃ z, Compatible z ∧ z l = x) := by
  rw [exact_image h ht,limit_image]

theorem least_layer (l m : ℕ) (hl : 2 ≤ l) (hm : l ≤ m) {v : H 1} (hv : v ≠ 0) :
    (∀ x : Coeffs H, (∃ y, level m y ∧ cut l y = x) ↔
                    (∃ y, Compatible y ∧ y l = x)) ↔ 2*l-1 ≤ m := by
  constructor
  · intro h
    apply (sharp hl hm hv).mp
    intro y hy
    exact ((limit_image _ _).mp ((h _).mp ⟨y,hy,rfl⟩)).2
  · intro h x
    exact reaches _ _ hm (by omega) x

end LiftWitness
