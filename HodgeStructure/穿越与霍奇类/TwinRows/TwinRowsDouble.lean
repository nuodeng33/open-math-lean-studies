import TwinRowsSlots

namespace TwinRows

open Function Finset
open scoped Classical

variable {I V : Type*}

def flip (a : I → Bool) (b : Bool) (i : I) : Bool :=
  if b then !(a i) else a i

def useSlot (f : I × Bool → V × Bool) (a : I → Bool) (b : Bool) (i : I) : V :=
  (f (i,flip a b i)).1

theorem first [Finite I] (f : I × Bool → V × Bool) (hf : Injective f) :
    ∃ a : I → Bool, Injective (useSlot f a false) := by
  obtain ⟨g,hg,he⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective'
    (cells f)).mp (covers f hf)
  choose a ha using fun i => (cell_iff f i _).mp (he i)
  have hh : useSlot f a false = g := funext ha
  exact ⟨a,hh.symm ▸ hg⟩

theorem two_bool {a b c : Bool} (ha : a ≠ c) (hb : b ≠ c) : a = b := by
  cases a <;> cases b <;> cases c <;> simp_all

end TwinRows
