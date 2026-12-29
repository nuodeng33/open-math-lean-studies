module

public import LogRank.ColumnCostThreshold
public import LogRank.RectangleWitness

/-! A monochromatic rectangle supplies the paired identity, with both feature dimensions equal to one. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ColumnCost

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real BinaryGrowth StatePick
variable {ε : ℝ} [Fintype X] [Fintype Y] [Fintype Z]

variable {f : X → Y → Bool} {a p j u : ℕ}

open Abundant

def Two (f : X → Y → Bool) (u : ℕ) :=
  ∃ (Z I : Type) (_ : Fintype Z) (_ : Fintype I)
    (C : Matrix X Z ℝ) (U : Matrix X I ℝ) (A : Y → Matrix X Z ℝ)
    (B : Y → Matrix X I ℝ) (G : X → Finset Y),
    Paired f C U A B G u ∧
    Fintype.card X * Fintype.card Y ≤ 2^u * ∑ x, (G x).card ∧
    (∑ y, min (A y*Cᵀ).rank (B y*Uᵀ).rank) ≤ Fintype.card Y * 2^u

theorem Two.affordable (h : Two f u) : Affordable f u := by
  obtain ⟨Z,I,_,_,C,U,A,B,G,hc,hg,hr⟩ := h
  exact from_pairing hc hg hr

theorem rectangle {b : Bool} {S : Finset X} {T : Finset Y} (hu : 1 ≤ u)
    (ht : Fintype.card X*Fintype.card Y ≤ 2^u*(S.card*T.card))
    (hh : ∀ i ∈ S, ∀ j ∈ T, f i j = b) : Two f u := by
  let C : Matrix X (Fin 1) ℝ := Matrix.of (letter S)
  let A := fun y : Y => Matrix.of fun _ : X => fun _ : Fin 1 => if y ∈ T then (1:ℝ) else 0
  let B := fun y : Y => Matrix.of fun _ : X => fun _ : Fin 1 =>
    if y ∈ T then (if b then (-1:ℝ) else 1) else 0
  let G := fun x => if x ∈ S then T else ∅
  refine ⟨Fin 1,Fin 1,inferInstance,inferInstance,C,C,A,B,G,⟨?_,?_,?_⟩,?_,?_⟩
  · intro i
    by_cases hi : i ∈ S <;> norm_num [C,letter,hi,dotProduct]
  · intro x y hy
    obtain ⟨hx,hy'⟩ : x ∈ S ∧ y ∈ T := by
      by_cases hs : x ∈ S
      · exact ⟨hs,by simpa [G,hs] using hy⟩
      simp [G,hs] at hy
    have hu' : (1:ℝ) ≤ u := by exact_mod_cast hu
    cases b <;> norm_num [A,B,C,letter,Matrix.mul_apply,dotProduct,hx,hy'] <;> linarith
  · intro y x i
    by_cases hi : i ∈ S
    · by_cases hy : y ∈ T
      · simp [B,A,C,letter,Matrix.mul_apply,hi,hy,Paths.signed,hh i hi y hy]
      simp [B,A,C,Matrix.mul_apply,hy]
    simp [B,A,C,letter,Matrix.mul_apply,hi]
  · apply ht.trans
    apply Nat.mul_le_mul_left
    rw [← smul_eq_mul,← sum_const]
    exact (sum_le_sum (s := S) fun x hx => le_of_eq (by simp [G,hx] :
      T.card = (G x).card)).trans (sum_le_sum_of_subset (subset_univ _))
  rw [← card_univ,← smul_eq_mul,← sum_const]
  exact sum_le_sum fun y _ => (min_le_left _ _).trans
    ((rank_mul_le_left _ _).trans ((rank_le_card_width _).trans (by
      rw [Fintype.card_fin]; exact Nat.one_le_pow _ _ (by decide))))

end LogRank.ColumnCost
