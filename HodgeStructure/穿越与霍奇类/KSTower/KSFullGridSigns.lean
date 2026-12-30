import KSFullFiniteMC
import NineLift

namespace KSGrid
open NineTable Finset KSTower

abbrev Node := V × V
abbrev Weight := V → V → ℤ
abbrev Diagram (R : Type*) := V → V → V → R

/-- Row is target, column is source. -/
def signed (i j : V) : ℤ :=
  if levels i = levels j + 1 then
    if (j = 6 ∧ i = 5) ∨ j = 1 ∨ (j = 4 ∧ i = 7) then -1 else 1
  else 0

def rev (i j : V) := signed j i

def height (p : Node) : ℕ := levels p.1 + (4 - levels p.2)

theorem signedArrows : ∀ e, signed (dst e) (src e) = step e := by decide +kernel

theorem signedSupport : ∀ i j, signed i j ≠ 0 ↔ ∃ e, dst e = i ∧ src e = j := by
  decide +kernel

theorem layerStep (i j : V) (h : signed i j ≠ 0) : levels i = levels j + 1 := by
  obtain ⟨e,rfl,rfl⟩ := (signedSupport _ _).mp h
  exact grading e

theorem heightBound : ∀ p, height p ≤ 8 := by decide +kernel

theorem levelsBound : ∀ i, levels i ≤ 4 := by decide +kernel

def cancels (w : Weight) := ∀ i j, ∑ k, w i k * w k j = 0

theorem leftCancellation : cancels signed := by
  simp only [cancels,Fin.sum_univ_succ]
  decide +kernel

theorem rightCancellation : cancels rev := by
  intro i j
  simp only [rev,mul_comm (signed _ i)]
  exact leftCancellation j i

variable {R : Type*} [Ring R]

def side (w : Weight) (X : Diagram R) (b i j : V) := w i j • X b i j

def lanes (w : Weight) (X : Diagram R) : Matrix Node Node R :=
  Matrix.of fun p q => if p.2 = q.2 then side w X p.2 p.1 q.1 else 0

def turn (A : Matrix Node Node R) : Matrix Node Node R :=
  A.submatrix Prod.swap Prod.swap

def L (X : Diagram R) := lanes signed X
def Rv (Y : Diagram R) := turn (lanes rev Y)

def table (X Y : Diagram R) := L X + Rv Y

theorem entryL (X : Diagram R) (i j k l : V) :
    L X (i,j) (k,l) = if j=l then signed i k • X j i k else 0 := rfl

theorem entryR (Y : Diagram R) (i j k l : V) :
    Rv Y (i,j) (k,l) = if i=k then signed l j • Y i j l else 0 := rfl

theorem tableWeight (X Y : Diagram R) : weight height 1 (table X Y) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  simp only [height] at h
  rw [table,Matrix.add_apply,entryL,entryR]
  have a : (if j=l then signed i k • X j i k else 0) = 0 := by
    split
    · subst l
      have e : signed i k = 0 := by
        by_contra g
        have m := layerStep i k g
        omega
      rw [e,zero_smul]
    · rfl
  have b : (if i=k then signed l j • Y i j l else 0) = 0 := by
    split
    · subst k
      have e : signed l j = 0 := by
        by_contra g
        have m := layerStep l j g
        have := levelsBound l
        omega
      rw [e,zero_smul]
    · rfl
  rw [a,b,add_zero]

end KSGrid
