module

public import RankCompetition.NR01.TransferScaleFour
public import RankCompetition.NR01.TransferScaleGaps
public import RankCompetition.NR01.TransferScaleMask

/-! The first candidate width. In an arbitrary width-nine
real factorization at order at least 21, either four labels
have some unresolved product or both factor supports have a
realization over the real cyclotomic field after one global
scaling. The latter supports work under all primitive powers. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped Classical

namespace RankCompetition.NR01.Transfer.Scale

variable {n r : ℕ} {U : Fin n → Fin r → ℝ} {V : Fin r → Fin n → ℝ}

def unfinished (P : Pattern n r) :=
  univ.filter fun l => ∃ i j, Gap P i l j

def Matches (U : Fin n → Fin r → ℝ) (V : Fin r → Fin n → ℝ) (X : Fin r → Term n) :=
  ∀ l, (∀ i, (X l).u i = 0 ↔ U i l = 0) ∧ ∀ j, (X l).v j = 0 ↔ V l j = 0

def Compatible (U : Fin n → Fin r → ℝ) (V : Fin r → Fin n → ℝ) :=
  ∃ X, Gives X ∧ Matches U V X ∧ Realized X ∧
    ∀ k, Nat.Coprime k n → ∃ Y, Image k X Y

lemma prepare (hn : 3 ≤ n)
    (hu : ∀ i l, 0 ≤ U i l) (hv : ∀ l j, 0 ≤ V l j)
    (he : ∀ i j, slack n i j = ∑ l, U i l * V l j) :
    ∃ X, Gives X ∧ Matches U V X ∧ pattern (table X) = mask U V := by
  have hc := mul_pos (by norm_num : (0:ℝ) < 2) (Odd.Gon.cos_pos hn)
  let X : Fin r → Term n := fun l => ⟨fun i => 2*cos (theta n)*U i l,V l,
    fun i => mul_nonneg hc.le (hu _ _),hv l⟩
  refine ⟨X,?_,?_,?_⟩
  · intro i j
    rw [he,mul_sum]
    exact sum_congr rfl fun _ _ => mul_assoc _ _ _
  · intro l
    exact ⟨fun i => by simp [X,(Odd.Gon.cos_pos hn).ne'],fun _ => Iff.rfl⟩
  funext i l j
  apply propext
  change 2*cos (theta n)*U i l*V l j ≠ 0 ↔ 0 < U i l*V l j
  rw [mul_assoc,mul_ne_zero_iff,and_iff_right hc.ne']
  exact ⟨fun h => (mul_nonneg (hu _ _) (hv _ _)).lt_of_ne h.symm,fun h => h.ne'⟩

theorem original_cases (hn : 3 ≤ n) (hm : Exact n r) (hr : 3 ≤ r)
    (hc : 2*Incidence.room (r-3) < n)
    (hu : ∀ i l, 0 ≤ U i l) (hv : ∀ l j, 0 ≤ V l j)
    (he : ∀ i j, slack n i j = ∑ l, U i l * V l j) :
    Compatible U V ∨ 4 ≤ (unfinished (mask U V)).card := by
  obtain ⟨X,hX,hp,ht⟩ := prepare hn hu hv he
  by_cases hh : (Marked X).card ≤ 3
  · obtain ⟨Y,hY,hq,hy⟩ := at_most_three hn hm hr hc hX hh
    exact .inl ⟨Y,hY,fun l => ⟨fun i => ((hq l).1 i).trans ((hp l).1 i),
      fun j => ((hq l).2 j).trans ((hp l).2 j)⟩,hy,fun _ hk =>
        hY.image (by omega) hk fun l i j =>
          (hy.regular l i j).change (by omega) (Nat.coprime_one_left _) hk⟩
  right
  refine (show 4 ≤ (Marked X).card by omega).trans (card_le_card ?_)
  intro l hl
  rw [← ht]
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  by_contra! hf
  exact (mem_filter.mp hl).2 fun i j =>
    (not_not.mp (hf i j) : Known (pattern (table X)) i l j).field hX.entries
      (by omega) (Nat.coprime_one_left _)

theorem width_nine (hn : 21 ≤ n)
    {U : Fin n → Fin 9 → ℝ} {V : Fin 9 → Fin n → ℝ}
    (hu : ∀ i l, 0 ≤ U i l) (hv : ∀ l j, 0 ≤ V l j)
    (he : ∀ i j, slack n i j = ∑ l, U i l * V l j) :
    Compatible U V ∨ 4 ≤ (unfinished (mask U V)).card := by
  have ht : Incidence.room (9-3) ≤ 8 := Incidence.room_small (by decide) (by decide)
  have hm : Exact n 9 := Incidence.minimal (r := 8) (by omega) (by decide) (by decide)
    (show 20 < n by omega) ⟨U,V,hu,hv,he⟩
  exact original_cases (by omega) hm (by decide) (by omega) hu hv he

end RankCompetition.NR01.Transfer.Scale
