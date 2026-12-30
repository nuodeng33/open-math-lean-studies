/-! Two projected lift phases, exact removal of a previous translation. -/
namespace PrimeSweep
variable {R : Type} [Lean.Grind.Field R]
theorem twice (x y u v : R)
    (h : x-u*y=0) (k : x-v*y=0) (ne : u ≠ v) :
    x=0 ∧ y=0 := by grind

theorem every_column {I : Type} (s : R) (v a b : I → R)
    (hne : ∀ i, a i ≠ b i)
    (h : ∀ i, s-a i*v i=0) (k : ∀ i, s-b i*v i=0) :
    ∀ i, v i=0 := fun i => (twice _ _ _ _ (h i) (k i) (hne i)).2

theorem kill_column {I : Type} (u : R) (f : I → R)
    (h : u ≠ 1) (t : ∀ i, u*f i=f i) :
    ∀ i, f i=0 := by
  intro i
  have a := t i
  grind

theorem remove_translation {A : Type} [Lean.Grind.CommRing A]
    (p x y a b : A) (h : y=p*b) :
    y-p*b=0 ∧ ∃ t, (x-p*a)-x=p*t := by
  exact ⟨by grind,-a,by grind⟩

end PrimeSweep
