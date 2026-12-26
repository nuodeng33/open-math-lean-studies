module

public import RankCompetition.NR01.TransferThirtyValues
public import RankCompetition.NR01.TransferNineClean

/-! Combinatorial data of one completely visible simple
slice with nine coordinates. Each pivot has a unique
endpoint and is reversible. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped Classical

namespace RankCompetition.NR01.Odd.Thirty

def live (x : Label → ℝ) : Finset Label := (Slice.active x)ᶜ

lemma live_iff {x : Label → ℝ} {i : Label} : i ∈ live x ↔ x i ≠ 0 := by
  rw [live,mem_compl,Slice.mem_active]

structure Side where
  val : Site → Label → ℝ
  nn : ∀ i l, 0 ≤ val i l
  card : ∀ i, (live (val i)).card = 4
  inj : Function.Injective (fun i => live (val i))
  pivot : ∀ i l, l ∉ live (val i) →
    ∃! j, l ∈ live (val j) ∧ live (val j) ⊆ insert l (live (val i))

namespace Side

variable (A : Side)

def mask (i : Site) := live (A.val i)
def Step (i j : Site) (l : Label) :=
  l ∉ A.mask i ∧ l ∈ A.mask j ∧ A.mask j ⊆ insert l (A.mask i)

def Adj (i j : Site) := ∃ l, A.Step i j l

lemma size (i : Site) : (A.mask i).card = 4 := A.card i

lemma on {i : Site} {l : Label} : l ∈ A.mask i ↔ A.val i l ≠ 0 := live_iff

lemma off {i : Site} {l : Label} : l ∉ A.mask i ↔ A.val i l = 0 := by rw [on,not_not]

lemma pos {i : Site} {l : Label} (hl : l ∈ A.mask i) : 0 < A.val i l :=
  (A.nn _ _).lt_of_ne (Ne.symm (A.on.mp hl))

lemma next {i : Site} {l : Label} (hl : l ∉ A.mask i) :
    ∃ j, A.Step i j l := by
  obtain ⟨j,hj⟩ := (A.pivot i l hl).exists
  exact ⟨j,hl,hj⟩

variable {A} {i j k : Site} {l m : Label}

lemma Step.unique (h : A.Step i j l) (g : A.Step i k l) : j = k :=
  (A.pivot i l h.1).unique h.2 g.2

lemma Step.ne (h : A.Step i j l) : i ≠ j := fun e => h.1 (e.symm ▸ h.2.1)

lemma Step.diff (h : A.Step i j l) : ∃ m ∈ A.mask i, m ∉ A.mask j := by
  by_contra! hh
  have ht : A.mask i = A.mask j :=
    eq_of_subset_of_card_le (fun m hm => hh m hm) (by rw [A.size,A.size])
  exact h.1 (ht.symm ▸ h.2.1)

lemma Step.reverse (h : A.Step i j l) (hm : m ∈ A.mask i) (hm' : m ∉ A.mask j) :
    A.Step j i m := by
  have he : insert m (A.mask j) = insert l (A.mask i) :=
    eq_of_subset_of_card_le (insert_subset (mem_insert_of_mem hm) h.2.2)
      (by rw [card_insert_of_notMem hm',card_insert_of_notMem h.1,A.size,A.size])
  exact ⟨hm',hm,by rw [he];exact subset_insert _ _⟩

lemma Adj.symm (h : A.Adj i j) : A.Adj j i := by
  obtain ⟨l,h⟩ := h
  obtain ⟨m,hm,hm'⟩ := h.diff
  exact ⟨m,h.reverse hm hm'⟩

lemma Adj.ne (h : A.Adj i j) : i ≠ j := by obtain ⟨_,h⟩ := h;exact h.ne

end Side

end RankCompetition.NR01.Odd.Thirty
