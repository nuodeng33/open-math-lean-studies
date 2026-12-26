module

public import TensorFrontiers.TR19.Hopf.Signs
public import TensorFrontiers.TR19.Hopf.Count

/-! A signed coordinate function in each output slot supplies the three independent reflection laws. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TensorFrontiers.TR19.Hopf

open Borsuk

abbrev Domain (r s t : ℕ) := Point r × Point s × Point t

structure Test (r s t p : ℕ) where
  χ : Fin p → Character
  f : Point r → Point s → Point t → Point p
  hc : Continuous (fun u : Domain r s t => f u.1 u.2.1 u.2.2)
  hx : ∀ x y z i, f (-x) y z i = if (χ i).1 then -f x y z i else f x y z i
  hy : ∀ x y z i, f x (-y) z i = if (χ i).2.1 then -f x y z i else f x y z i
  hz : ∀ x y z i, f x y (-z) i = if (χ i).2.2 then -f x y z i else f x y z i

namespace Test

variable {r s t p : ℕ} [NeZero r] [NeZero s] [NeZero t] (T : Test r s t p)

def stamp (i : Fin p) : Mark (Point r) (Point s) (Point t) where
  rule := T.χ i
  sign x y z := scalar (T.f x y z i)
    (orient (T.χ i).1 x + orient (T.χ i).2.1 y + orient (T.χ i).2.2 z)

def marks := List.ofFn T.stamp

theorem marks_rules : T.marks.map Mark.rule = List.ofFn T.χ := by
  simp [marks,List.map_ofFn,Function.comp_def,stamp]

theorem marks_length : T.marks.length = p := by simp [marks]

theorem mem {m} : m ∈ T.marks ↔ ∃ i, T.stamp i = m := by
  simp [marks,List.mem_ofFn]

theorem laws : Laws T.marks := by
  constructor
  · intro m hm x y z hx _ _
    obtain ⟨i,rfl⟩ := T.mem.mp hm
    apply scalar_flip _ _ _ _ _ (T.hx x y z i)
    have he := orient_neg (T.χ i).1 x hx
    simp only [actX,id_eq]
    grind
  · intro m hm x y z _ hy _
    obtain ⟨i,rfl⟩ := T.mem.mp hm
    apply scalar_flip _ _ _ _ _ (T.hy x y z i)
    have he := orient_neg (T.χ i).2.1 y hy
    simp only [actY,id_eq]
    grind
  intro m hm x y z _ _ hz
  obtain ⟨i,rfl⟩ := T.mem.mp hm
  apply scalar_flip _ _ _ _ _ (T.hz x y z i)
  have he := orient_neg (T.χ i).2.2 z hz
  simp only [actZ,id_eq]
  grind

end Test

end TensorFrontiers.TR19.Hopf
