module

public import RankCompetition.NR01.TransferScaleBoth

/-! The combined finite support obstructions at the first
two widths where the proposed lower bound is in question. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped Classical

namespace RankCompetition.NR01.Transfer.Scale

variable {n r : ℕ} {U : Fin n → Fin r → ℝ} {V : Fin r → Fin n → ℝ}

def Rigid (U : Fin n → Fin r → ℝ) (V : Fin r → Fin n → ℝ) :=
  FieldVersion (coefficientOrder n) U V ∧ ∀ k, Nat.Coprime k n → Signable (mask U V) k

def Blocked (P : Pattern n r) := 4 ≤ (unfinished P).card ∧ ∃ l, Both P l

lemma Compatible.rigid (h : Compatible U V) (hn : 3 ≤ n)
    (hu : ∀ i l, 0 ≤ U i l) (hv : ∀ l j, 0 ≤ V l j) : Rigid U V := by
  refine ⟨?_,fun _ => h.signable hu hv⟩
  unfold coefficientOrder
  split
  next ho => exact h.odd hn ho
  exact h.field hn

theorem alternative (hn : 3 ≤ n)
    (hu : ∀ i l, 0 ≤ U i l) (hv : ∀ l j, 0 ≤ V l j)
    (he : ∀ i j, slack n i j = ∑ l, U i l * V l j) (ha : Alternative U V) :
    Rigid U V ∨ Blocked (mask U V) := by
  rcases ha with h|h
  · exact Or.inl h
  rcases both hn hu hv he with hh|hh
  · exact Or.inl (hh.rigid hn hu hv)
  exact Or.inr ⟨h,hh⟩

theorem necessary (hn : 3 ≤ n)
    (hr : r = 9 ∧ 21 ≤ n ∨ r = 10 ∧ 31 ≤ n)
    (hu : ∀ i l, 0 ≤ U i l) (hv : ∀ l j, 0 ≤ V l j)
    (he : ∀ i j, slack n i j = ∑ l, U i l * V l j) :
    Pass (mask U V) ∧ Angular U V ∧ (Rigid U V ∨ Blocked (mask U V)) := by
  have ht : Pass (mask U V) ∧ Angular U V ∧ Alternative U V := by
    rcases hr with ⟨rfl,ht⟩|⟨rfl,ht⟩
    · exact first_tests ht hu hv he
    exact second_tests ht hu hv he
  exact ⟨ht.1,ht.2.1,alternative hn hu hv he ht.2.2⟩

end RankCompetition.NR01.Transfer.Scale
