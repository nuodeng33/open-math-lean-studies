module

public import RankCompetition.NR01.TransferScaleFull
public import RankCompetition.NR01.TransferScaleRational
public import RankCompetition.NR01.TransferCutInterval
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! The scaled sum of any three terms of a minimum-width
factorization has rank three. When all terms outside the
block are in the coefficient field the block sum is too. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Module Real
open scoped Classical Matrix

namespace RankCompetition.NR01.Transfer.Scale
open OddPower

variable {n r s : ℕ} {X : Fin r → Term n} {B : Finset (Fin r)}

def block (X : Fin r → Term n) (B : Finset (Fin r)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∑ l ∈ B, (X l).val i j

lemma block_sum (h : Gives X) (B : Finset (Fin r)) (i j) :
    block X B i j + block X Bᶜ i j = 2*cos (theta n)*slack n i j := by
  rw [← h i j]
  exact sum_add_sum_compl B (fun l => (X l).val i j)

lemma block_known (h : Gives X) (hn : 0 < n)
    (hr : ∀ l ∈ Bᶜ, Regular 1 (X l)) (i j) : RationalAt n (block X B i j) := by
  rw [eq_sub_of_add_eq (block_sum h B i j)]
  apply Defined.sub ⟨_,entry hn 1 i j⟩
  unfold block
  rw [Matrix.of_apply]
  exact Defined.total fun l hl => hr l hl i j

lemma add_block (X : Fin r → Term n) (D : Finset (Fin r))
    {M : Fin n → Fin n → ℝ} (hm : Factors M s) :
    Factors (fun i j => M i j + block X D i j) (s+D.card) := by
  induction D using Finset.induction_on with
  | empty => simpa [block] using hm
  | @insert k D hk ih =>
    rw [card_insert_of_notMem hk,← Nat.add_assoc]
    apply ih.prepend (X k).u (X k).v (X k).un (X k).vn
    intro i j
    simp only [block,Matrix.of_apply,sum_insert hk,Term.val]
    ring

lemma block_lower (hn : 3 ≤ n) (h : Gives X) (hm : Exact n r) (hb : B.card = 3) :
    3 ≤ (block X B).rank := by
  by_contra! ht
  have h₀ (i j) : 0 ≤ block X B i j :=
    sum_nonneg (fun l _ => mul_nonneg ((X l).un i) ((X l).vn j))
  have hr : finrank ℝ (Submodule.span ℝ (Set.range (block X B).row)) ≤ 2 :=
    by rw [Matrix.finrank_span_range_row];omega
  have hf : Factors (block X B).row 2 :=
    Cuts.two_terms (L := Submodule.span ℝ (Set.range (block X B).row)) _
      (fun i => Submodule.subset_span ⟨i,rfl⟩) h₀ hr
  obtain ⟨u,v,hu,hv,he⟩ := add_block X Bᶜ hf
  have hc := mul_pos (by norm_num : (0:ℝ) < 2) (Odd.Gon.cos_pos hn)
  have hs : Factors (slack n) (2+Bᶜ.card) := by
    refine ⟨fun i l => u i l / (2*cos (theta n)),v,fun _ _ => div_nonneg (hu _ _) hc.le,hv,?_⟩
    intro i j
    apply mul_left_cancel₀ hc.ne'
    rw [← block_sum h B,mul_sum]
    refine (he i j).trans (sum_congr rfl fun l _ => ?_)
    field_simp [(Odd.Gon.cos_pos hn).ne']
  have hl := hm.2 hs
  rw [card_compl,Fintype.card_fin,hb] at hl
  have := card_le_univ B
  rw [Fintype.card_fin,hb] at this
  omega

end RankCompetition.NR01.Transfer.Scale
