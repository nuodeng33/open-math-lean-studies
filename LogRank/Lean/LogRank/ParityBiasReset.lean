module

public import LogRank.EvenPanel

/-! Exchange each uniquely addressed bit with a separate fair bit.
The old dictionary keeps all multiply addressed entries. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ParityGrid

open Finset Grid Signal FourTree LogRank.Positive
variable {t n q u : ℕ}

def uniqueRead (c : Rows t n q) (j : Leaf n) (z : Fin q) (i : Fin t) : Prop :=
  c i j = z ∧ j ∉ overlap c i

theorem uniqueRead_eq {c : Rows t n q} {j : Leaf n} {z : Fin q} {i k : Fin t}
    (hi : uniqueRead c j z i) (hk : uniqueRead c j z k) : i = k := by
  by_contra h
  apply hk.2
  exact mem_filter.mpr ⟨mem_univ _,i,h,hi.1.trans hk.1.symm⟩

open scoped Classical in
def reset (c : Rows t n q) (w : Word n q) (r : Refresh t n) : Word n q :=
  fun j z => if h : ∃ i, uniqueRead c j z i then r h.choose j else w j z

theorem reset_read (c : Rows t n q) (w : Word n q) (r : Refresh t n)
    (i : Fin t) (j : Leaf n) :
    reset c w r j (c i j) = if j ∈ overlap c i then w j (c i j) else r i j := by
  classical
  by_cases hj : j ∈ overlap c i
  · have he : ¬ ∃ k, uniqueRead c j (c i j) k := by
      rintro ⟨k,hk⟩
      by_cases h : k = i
      · subst k
        exact hk.2 hj
      exact hk.2 (mem_filter.mpr ⟨mem_univ _,i,Ne.symm h,hk.1.symm⟩)
    rw [reset,dite_eq_right he,ite_eq_left hj]
  have he : ∃ k, uniqueRead c j (c i j) k := ⟨i,rfl,hj⟩
  rw [reset,dite_eq_left he,ite_eq_right hj,uniqueRead_eq he.choose_spec
    (show uniqueRead c j (c i j) i from ⟨rfl,hj⟩)]

def swapFresh (c : Rows t n q) (p : Word n q × Refresh t n) :
    Word n q × Refresh t n :=
  (reset c p.1 p.2, fun i j => if j ∈ overlap c i then p.2 i j else p.1 j (c i j))

theorem swapFresh_twice (c : Rows t n q) : Function.Involutive (swapFresh c) := by
  classical
  rintro ⟨w,r⟩
  apply Prod.ext
  · funext j z
    change reset c (reset c w r) (swapFresh c (w,r)).2 j z = w j z
    by_cases he : ∃ i, uniqueRead c j z i
    · obtain ⟨i,hi⟩ := he
      rw [← hi.1,reset_read,ite_eq_right hi.2]
      exact ite_eq_right hi.2
    simp only [reset,dite_eq_right he]
  funext i j
  simp only [swapFresh,reset_read]
  by_cases h : j ∈ overlap c i <;> simp [h]

end LogRank.ParityGrid
