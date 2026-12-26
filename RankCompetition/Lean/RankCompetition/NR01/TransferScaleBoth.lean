module

public import RankCompetition.NR01.TransferScaleMix
public import RankCompetition.NR01.TransferScaleTests

/-! For any orders and any width, failure of a support-preserving
coefficient-field transfer requires a term whose unresolved cells
meet every one of its live rows and every one of its live columns. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped Classical

namespace RankCompetition.NR01.Transfer.Scale

variable {n r : ℕ} {X : Fin r → Term n}

lemma oriented (hn : 0 < n) (h : Gives X) (ha : ∀ l, Oriented (X l)) :
    ∃ Y, Gives Y ∧ Preserves X Y ∧ Realized Y := by
  choose Z hz ht using fun l => (ha l).factor hn
  have hg : Gives Z := fun i j =>
    (sum_congr rfl fun l _ => (hz l).1 i j).trans (h i j)
  obtain ⟨Y,hY,hp,hr⟩ := mixed hn hg ht
  exact ⟨Y,hY,fun l => ⟨fun i => ((hp l).1 i).trans ((hz l).2.1 i),
    fun j => ((hp l).2 j).trans ((hz l).2.2 j)⟩,hr⟩

def Both (P : Pattern n r) (l : Fin r) :=
  (∃ i j, P i l j) ∧
    (∀ i j, P i l j → ∃ a, Gap P i l a) ∧
    (∀ i j, P i l j → ∃ b, Gap P b l j)

lemma exceptional_both (hn : 0 < n) (h : Gives X) {l : Fin r} (hl : ¬Oriented (X l)) :
    Both (pattern (table X)) l := by
  have hk (i j) (hh : Known (pattern (table X)) i l j) :
      RationalAt n ((X l).val i j) := hh.field h.entries hn (Nat.coprime_one_left _)
  have he : ¬Regular 1 (X l) := fun hr => hl (Or.inl hr)
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := live_of_not_regular he
  refine ⟨⟨i,j,mul_ne_zero hi hj⟩,?_,?_⟩
  · intro x y hp
    have hp' : (X l).u x ≠ 0 := (mul_ne_zero_iff.mp (show (X l).val x y ≠ 0 from hp)).1
    by_contra! hh
    exact hl (.inr (.inl ⟨x,hp',fun a => hk x a (not_not.mp (hh a))⟩))
  intro x y hp
  have hp' : (X l).v y ≠ 0 := (mul_ne_zero_iff.mp (show (X l).val x y ≠ 0 from hp)).2
  by_contra! hh
  apply hl
  refine .inr (.inr ⟨y,hp',fun b => ?_⟩)
  have hf : (X l).flip.val y b = (X l).val b y := mul_comm _ _
  rw [hf]
  exact hk b y (not_not.mp (hh b))

variable {U : Fin n → Fin r → ℝ} {V : Fin r → Fin n → ℝ}

theorem both (hn : 3 ≤ n)
    (hu : ∀ i l, 0 ≤ U i l) (hv : ∀ l j, 0 ≤ V l j)
    (he : ∀ i j, slack n i j = ∑ l, U i l * V l j) :
    Compatible U V ∨ ∃ l, Both (mask U V) l := by
  obtain ⟨X,hX,hp,ht⟩ := prepare hn hu hv he
  by_cases hh : ∀ l, Oriented (X l)
  · obtain ⟨Y,hY,hq,hy⟩ := oriented (by omega) hX hh
    exact .inl ⟨Y,hY,fun l => ⟨fun i => ((hq l).1 i).trans ((hp l).1 i),
      fun j => ((hq l).2 j).trans ((hp l).2 j)⟩,hy,fun _ hk =>
        hY.image (by omega) hk fun l i j =>
          (hy.regular l i j).change (by omega) (Nat.coprime_one_left _) hk⟩
  push Not at hh
  obtain ⟨l,hl⟩ := hh
  right
  rw [← ht]
  exact ⟨l,exceptional_both (by omega) hX hl⟩

end RankCompetition.NR01.Transfer.Scale
