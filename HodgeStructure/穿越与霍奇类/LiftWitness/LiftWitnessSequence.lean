import LiftWitnessWindow

namespace LiftWitness

variable {H : ℕ → Type*} [∀ i, AddCommGroup (H i)]

def Table (H : ℕ → Type*) [∀ i, AddCommGroup (H i)] :
    AddSubgroup (ℕ → Coeffs H) where
  carrier := {x | Compatible x}
  zero_mem' := by
    have h : series (0 : ℕ → H 0) = 0 := by
      funext l r w
      by_cases hr : r = 0
      · subst r
        simp [series_value]
      · exact series_high _ _ _ (Nat.pos_of_ne_zero hr) _
    exact h ▸ compatible_series 0
  add_mem' := by
    intro x y hx hy
    change Compatible x at hx
    change Compatible y at hy
    change Compatible (x+y)
    rw [← series_head x hx,← series_head y hy,← sum_series]
    exact compatible_series _
  neg_mem' := by
    intro x hx
    change Compatible x at hx
    constructor
    · intro l r w h
      change -(x l r w) = 0
      rw [hx.1 _ _ _ h,neg_zero]
    · intro l m h
      funext r w
      have e := congrFun (congrFun (hx.2 _ _ h) r) w
      by_cases hp : Present l r w
      · simp [cut,hp] at e ⊢
        exact e
      · simp [cut,hp] at e ⊢
        exact e.symm

def limits : (ℕ → H 0) ≃+ Table H where
  toFun a := ⟨series a, compatible_series a⟩
  invFun x := headSeq x.1
  left_inv := head_series
  right_inv := fun x => Subtype.ext (series_head _ x.2)
  map_add' a b := Subtype.ext (sum_series a b)

theorem coeff_formula (x : Table H) (i : ℕ) :
    (limits.symm x) i = x.val (i+2) 0 (i+1) := rfl

end LiftWitness
