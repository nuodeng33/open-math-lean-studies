module

public import LogRank.SpreadEnergy
public import LogRank.ShiftSample

/-! Sign columns as functions of their binary labels. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Spread

open Finset Real
open scoped Classical
variable {A B C D I G : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype G]

open Matrix Module LogRankConjecture ProductGrowth
variable {X Y : Type} [Fintype X] [Fintype Y]

abbrev Word (X : Type) := X → ZMod 2
def word (f : X → Y → Bool) (y : Y) (x : X) : ZMod 2 := Translates.value (f x y)
def labels (f : X → Y → Bool) := univ.image (word f)

theorem in_labels (f : X → Y → Bool) (y : Y) : word f y ∈ labels f :=
  mem_image_of_mem _ (mem_univ _)

theorem bsum (x : ZMod 2) : x+x = 0 := by revert x; decide

omit [Fintype X] in
theorem binary_word (X : Type) : Binary (Word X) := by
  intro z
  funext x
  exact bsum _

def sgn (x : ZMod 2) : ℝ := if x = 0 then 1 else -1

theorem sgn_sq (x : ZMod 2) : sgn x * sgn x = 1 := by unfold sgn; split <;> norm_num

theorem sgn_add (x y : ZMod 2) : sgn (x+y) = sgn x * sgn y := by
  by_cases h : x = y
  · subst y; rw [bsum,sgn_sq]; simp [sgn]
  have hc : ∀ a b : ZMod 2, a ≠ b → a = 0 ∨ b = 0 := by decide
  rcases hc _ _ h with h'|h' <;> subst_vars <;> simp [sgn]

theorem sgn_ne {x y : ZMod 2} (h : x ≠ y) : sgn x * sgn y = -1 := by
  rw [← sgn_add]
  have he : ∀ x y : ZMod 2, x+y = 0 ↔ x=y := by decide
  simp [sgn,he,h]

def space (s : Finset (Word X)) : Angle.Functions X :=
  Submodule.span ℝ {v | ∃ z ∈ s, v = fun x => sgn (z x)}

def width (s : Finset (Word X)) := finrank ℝ (space s)

omit [Fintype X] in
theorem column {s : Finset (Word X)} {z : Word X} (hz : z ∈ s) :
    (fun x => sgn (z x)) ∈ space s := Submodule.subset_span ⟨z,hz,rfl⟩

omit [Fintype X] [Fintype Y] in
theorem word_eval (f : X → Y → Bool) (y : Y) (x : X) :
    sgn (word f y x) = Paths.signed f x y := by
  cases h : f x y <;> simp [Paths.signed,sgn,word,Translates.value,h]

theorem width_labels (f : X → Y → Bool) : width (labels f) = (Paths.signed f).rank := by
  rw [width,space,← Matrix.finrank_span_range_col]
  apply congrArg (fun s : Set (X → ℝ) => finrank ℝ (Submodule.span ℝ s))
  ext v
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨y,_,rfl⟩ := mem_image.mp hz
    exact ⟨y,funext fun x => (word_eval f y x).symm⟩
  rintro ⟨y,rfl⟩
  exact ⟨word f y,in_labels _ _,funext fun x => (word_eval f y x).symm⟩

end LogRank.Spread
