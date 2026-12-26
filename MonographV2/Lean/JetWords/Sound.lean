import JetWords.Rounding

namespace JetWords
noncomputable section

variable {m : Layout}

def shifted (x : Jet m) (i : Fin m.k) (r : ℤ) : Jet m :=
  ⟨x.c,x.a,fun j => x.q j + noise (m:=m) i r j⟩

def Extends {k : ℕ} (p : ℕ) (u u' : Fin k → ℝ) : Prop := ∀ j, j.val < p → u' j = u j

theorem shifted_value (x : Jet m) (i : Fin m.k) (r : ℤ) (v : X m → ℝ) (u : Fin m.k → ℝ) :
    (shifted x i r).value v u = x.value v u + (r:ℝ) * u i := by
  dsimp only [shifted, Jet.value]
  rw [dot_entry_add,dot_noise,← add_assoc]

theorem shifted_support (x : Jet m) (i : Fin m.k) (r : ℤ) (hx : x.Before i.val) :
    (shifted x i r).Before (i.val+1) := by
  intro j hj
  have h : j ≠ i := fun e => by subst j; omega
  simp [shifted, noise, h, hx j (by omega)]

private theorem absorb {y b r : ℝ} (h : |y-b| ≤ r) :
    ∃ z : ℝ, |z| ≤ 1 ∧ b+r*z = y := by
  rcases ((abs_nonneg _).trans h).eq_or_lt with he|hp
  · have hz := abs_eq_zero.mp (le_antisymm (h.trans_eq he.symm) (abs_nonneg _))
    exact ⟨0, by simp, by linarith⟩
  · refine ⟨(y-b)/r,?_,?_⟩
    · rw [abs_div, abs_of_pos hp]
      exact (div_le_one hp).mpr h
    · rw [mul_div_cancel₀ _ hp.ne']
      ring

/-- Allocate a single signed coordinate for the combined error. -/
theorem extend (x : Jet m) (i : Fin m.k) (r : ℤ) (hx : x.Before i.val)
    (v : X m → ℝ) {u : Fin m.k → ℝ} (hu : UnitBox u) (y : ℝ)
    (he : |y - x.value v u| ≤ (r:ℝ)) :
    ∃ u' : Fin m.k → ℝ, UnitBox u' ∧ Extends i.val u u' ∧
      (shifted x i r).value v u' = y := by
  obtain ⟨z,hz,h⟩ := absorb he
  let u' : Fin m.k → ℝ := fun j => if j = i then z else u j
  have ha : Extends i.val u u' := by
    intro j hj
    exact ite_eq_right (by intro hh; subst j; omega)
  refine ⟨u', ?_, ha, ?_⟩
  · intro j
    dsimp only [u']
    split
    · exact hz
    · exact hu j
  · rw [shifted_value, hx.value_eq v ha, show u' i = z by simp [u']]
    exact h

theorem clip_support (x y : Jet m) {p : ℕ} (hx : x.Before p) (hy : y.Before p) :
    (clipped x y).Before p := by
  intro j hj
  simp [clipped, second, outer, hx j hj, hy j hj]

theorem plus_support (x y : Jet m) {p : ℕ} (hx : x.Before p) (hy : y.Before p) :
    (addJet x y).Before (p+1) := by
  intro j hj
  simp [addJet, hx j (by omega : p ≤ j.val), hy j (by omega : p ≤ j.val)]

theorem minus_support (x y : Jet m) {p : ℕ} (hx : x.Before p) (hy : y.Before p) :
    (subJet x y).Before (p+1) := by
  intro j hj
  simp [subJet, hx j (by omega : p ≤ j.val), hy j (by omega : p ≤ j.val)]

theorem product_sound (x y : Jet m) (i : Fin m.k) (hx : x.Before i.val)
    (hy : y.Before i.val) {v : X m → ℝ} {u : Fin m.k → ℝ}
    (hv : UnitBox v) (hu : UnitBox u) {a b : ℝ}
    (ha : x.value v u = scale*a) (hb : y.value v u = scale*b) :
    (mulJet i x y).Before (i.val+1) ∧
    ∃ u' : Fin m.k → ℝ, UnitBox u' ∧ Extends i.val u u' ∧
      (mulJet i x y).value v u' = scale*(a*b) := by
  have h := clip_support x y hx hy
  refine ⟨shifted_support (clipped x y) i (budget x y) h,
    extend (clipped x y) i (budget x y) h v hu _ ?_⟩
  have eq : x.value v u * y.value v u / scale = scale*(a*b) := by
    rw [ha, hb, div_eq_iff scale_pos.ne']
    ring
  rw [← eq]
  exact rounding_and_tail x y hv hu

#print axioms product_sound
end
end JetWords
