import HurwitzParity
namespace Hurwitz

/-- The two multiplicity equations on the sphere. Choose the embedding
for which the total signed bias is nonnegative. -/
structure Sphere (s : List Entry) (p q f : ℕ) : Prop where
  good : valid s
  twice : 2 ≤ imag s
  dim : p + q + 16 = moved s + 2*f
  age : gap s = (p : ℤ) - q

variable {s : List Entry} {p q f a : ℕ}

theorem budget (d : Sphere s p q f) :
    (s.length : ℤ) + 3*imag s + defect s + 2*f = 2*(q : ℤ) + 16 := by
  have h := totals s
  obtain ⟨_,_,hd,ha⟩ := d
  omega

theorem sharp_bound (d : Sphere s p q f) (dim : a + 3 ≤ s.length) :
    a + 2*f + (p+q)%2 ≤ 2*q+7 := by
  have e := budget d
  have hx := penalty s d.good
  have t := d.twice
  have u := d.age
  omega

theorem forced (d : Sphere s 4 4 f) (dim : 18 ≤ s.length) :
    f = 0 ∧ imag s = 2 ∧ s.length = 18 ∧
      ∀ a ∈ s, a.bias = 0 ∧ a.moved = 1 + 3*a.tag := by
  have e := budget d
  have g := bound s d.good
  have t := d.twice
  have h := all_zero s d.good (by omega)
  refine ⟨by omega,by omega,by omega,?_⟩
  intro a ha
  have b := (neutral s d.good h).2 (by have := d.age; omega) a ha
  have q := h a ha
  unfold loss at q
  exact ⟨b,by omega⟩

end Hurwitz
