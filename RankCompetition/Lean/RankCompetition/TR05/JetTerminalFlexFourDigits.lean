module

public import RankCompetition.TR05.JetTerminalFlexFourScale

/-!
Pair opposite labels for the primary step and adjacent labels for the final
step. This same assignment works for all four possible remainders.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Terminal

namespace Four

variable {B C r n k u p q m t d e l : ℕ}

def endAt : Fin 4 → Fin 4 := ![1,0,3,2]
def primary : Fin 4 → Fin 4 := ![2,3,0,1]

theorem invol : Function.Involutive endAt := by intro i; fin_cases i <;> rfl

def turn : Equiv.Perm (Fin 4) := ⟨endAt,endAt,invol,invol⟩

def hit (i : Fin 4) := primary (endAt i)

def arrangement (n : Fin 4 → ℕ) : Net (Fin 4) := ⟨n,fun i => {primary i},turn⟩

theorem different : ∀ i, endAt i ≠ i := by decide
theorem distinct : ∀ i, i ≠ primary i := by decide
theorem separate : ∀ i, endAt i ≠ primary i := by decide
theorem facing : ∀ i j, endAt i = primary j ↔ j = hit i := by decide
theorem apart : ∀ i j, ¬(j = i ∨ j = endAt i ∨ j = hit i) ↔ j = primary i := by decide

variable (n : Fin 4 → ℕ) (i : Fin 4)

theorem inputs : (arrangement n).inputs i = {hit i} := by
  ext j
  simp only [Net.inputs, mem_filter, mem_univ, true_and, arrangement, mem_singleton]
  exact facing i j

theorem passive : ((arrangement n).busy i)ᶜ = {primary i} := by
  ext j
  rw [mem_compl, Net.busy, inputs]
  simp only [mem_insert, mem_singleton]
  exact apart i j

theorem sum_four :
    n i + n (primary i) + n (endAt i) + n (hit i) = ∑ j, n j := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fintype.sum_unique]
  change _ = n 0 + (n 1 + (n 2 + n 3))
  fin_cases i
  · change n 0 + n 2 + n 1 + n 3 = _
    omega
  · change n 1 + n 3 + n 0 + n 2 = _
    omega
  · change n 2 + n 0 + n 3 + n 1 = _
    omega
  · change n 3 + n 1 + n 2 + n 0 = _
    omega

def digit (w i : Fin 4) := if i.val < w.val then 1 else 0

theorem digital : ∀ w i : Fin 4,
    digit w i ≤ 1 ∧
    w.val/2 ≤ digit w i + digit w (primary i) ∧
    digit w i + digit w (primary i) ≤ w.val/2+w.val%2 ∧
    w.val/2 ≤ digit w (endAt i) + digit w (primary i) ∧
    digit w (endAt i) + digit w (primary i) ≤ w.val/2+w.val%2 ∧
    digit w i + digit w (endAt i) ≤ w.val/2+1 ∧
    (w.val/2 < digit w (endAt i) →
      w.val/2=0 ∧ w.val%2=1 ∧ digit w i + digit w (primary i)=0) := by decide

namespace Scale

variable (S : Scale B C r)

def word : Fin 4 := ⟨2*S.e+S.d, by have := S.digit; have := S.parity; omega⟩

def sizeAt (i : Fin 4) := S.k+S.t+Four.digit S.word i

theorem count : (∑ j, S.sizeAt j) = r := by
  have hg : ∀ w : Fin 4, Four.digit w 0 + Four.digit w 1 +
      Four.digit w 2 + Four.digit w 3 = w.val := by decide
  have hv := hg S.word
  have hw : S.word.val = 2*S.e+S.d := rfl
  have := S.middle
  have := S.size
  rw [← sum_four S.sizeAt 0]
  change S.sizeAt 0 + S.sizeAt 2 + S.sizeAt 1 + S.sizeAt 3 = r
  unfold sizeAt
  omega

theorem limits (i : Fin 4) : 0 < S.sizeAt i ∧ S.sizeAt i < B := by
  have := S.wide
  have := S.middle
  have ho := (digital S.word i).1
  have hs : S.word.val=2*S.e+S.d := rfl
  have hi : Four.digit S.word i = 0 ∨ 0 < S.word.val := by
    unfold Four.digit
    split <;> omega
  unfold sizeAt
  omega

end Scale

end Four

end RankCompetition.TR05.Jet.Terminal
