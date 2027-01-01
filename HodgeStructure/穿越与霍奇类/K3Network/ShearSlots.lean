import ShearLift

namespace KSShear

variable {B : Type} [AddCommGroup B]
variable {n : ℕ}

structure Ticket (j f g : ℤ) (t : Fin n) (x y : B) where
  i : ℤ
  c : ℤ
  lo : 16*(t.val : ℤ) < i
  hi : i ≤ 16*((t.val : ℤ)+1)
  twice : i+j = 2*c
  turn : out f (i+j-g)
  avoid : y ≠ c • x

theorem select (j f g : ℤ) (δ : Fin n → B × B) (nx : ∀ t, (δ t).1 ≠ 0) :
    Nonempty (∀ t : Fin n, Ticket j f g t (δ t).1 (δ t).2) := by
  classical
  have h (t : Fin n) : Nonempty (Ticket j f g t (δ t).1 (δ t).2) := by
    obtain ⟨i,c,lo,hi,tw,turn,avoid⟩ := chooseBridge (δ t).1 (δ t).2 (nx t) j f g t.val
    exact ⟨⟨i,c,lo,hi,tw,turn,avoid⟩⟩
  exact ⟨fun t => Classical.choice (h t)⟩

theorem slot_inj {j f g : ℤ} {δ : Fin n → B × B}
    (h : ∀ t : Fin n, Ticket j f g t (δ t).1 (δ t).2) :
    Function.Injective (fun t => (h t).i) := by
  intro a b ab
  have al := (h a).lo
  have au := (h a).hi
  have bl := (h b).lo
  have bu := (h b).hi
  exact Fin.ext (by dsimp at ab; omega)

/-- Simultaneous selection, with no return ticket and no collision of translations. -/
theorem batch (j f g : ℤ) (δ : Fin n → B × B) (nx : ∀ t, (δ t).1 ≠ 0) :
    ∃ h : ∀ t : Fin n, Ticket j f g t (δ t).1 (δ t).2,
      Function.Injective (fun t => (h t).i) ∧
      ∀ t, ¬ out ((h t).i+j-g) f ∧
           (twist (h t).c (δ t)).2 ≠ 0 ∧
           Function.Injective (bridge (h t).c (δ t)) ∧
           ∀ u, twist (h t).c (bridge (h t).c (δ t) u) =
             ((twist (h t).c u).1, -(twist (h t).c (u+δ t)).2) := by
  obtain ⟨h⟩ := select j f g δ nx
  refine ⟨h, slot_inj (δ:=δ) h, fun t =>
    ⟨asymm (h t).turn, ?_, bridge_inj _ _, marked _ _⟩⟩
  exact sub_ne_zero.mpr (h t).avoid

end KSShear