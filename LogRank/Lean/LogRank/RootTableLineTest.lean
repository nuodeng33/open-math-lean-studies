module

public import LogRank.RootTableCoordinates

/-! A one-dimensional constant output uses the direct first and second moments, with no ambient cost. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.RootTable

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open PairLaw RootSelect Real
variable {t c s ε δ l : ℝ}

variable [Fintype X] [Fintype Y] [Fintype I]
  {z : Matrix Y I ℝ} {S T : Finset Y} {f : X → Y → Bool} {u : ℕ}

omit [Fintype X] [Fintype Y] in
theorem line_cost {a w : I → ℝ} (hw : w ⬝ᵥ w ≤ 1)
    (hl : 1 ≤ RootPrice.budget a) :
    RootPrice.first a (line w) ≤ RootPrice.budget a ∧
    (∑ v, ∑ u, (RootPrice.diagProbe a (line w) u v)^2) ≤ RootPrice.budget a := by
  let x := ∑ i, a i * w i * w i
  have hx : x^2 ≤ RootPrice.budget a := by
    have hp := Angle.cs (fun i => a i * w i) w
    have he : (fun i => a i * w i) ⬝ᵥ (fun i => a i * w i) ≤ RootPrice.budget a := by
      apply sum_le_sum
      intro i _
      have hm : w i * w i ≤ 1 :=
        (single_le_sum (f := fun i => w i * w i) (fun _ _ => mul_self_nonneg _) (mem_univ i)).trans hw
      rw [mul_mul_mul_comm,← sq]
      exact mul_le_of_le_one_right (sq_nonneg _) hm
    exact hp.trans ((mul_le_of_le_one_right (Angle.nn _) hw).trans he)
  have hf : RootPrice.first a (line w) = x := by
    simp only [RootPrice.first,dotProduct,line,of_apply,Fintype.sum_unique,x,mul_assoc]
  rw [hf,Fintype.sum_unique,Fintype.sum_unique]
  exact ⟨le_of_sq_le_sq (hx.trans (by nlinarith)) (RootPrice.budget_nn _),hx⟩

omit [Fintype Y] in
theorem on_line [Nonempty X] (f : X → Y → Bool) (a : ℝ)
    (hf : ∀ x y, Paths.signed f x y = a) (w : I → ℝ)
    (hw : ∀ y ∈ T, mode z T y ⬝ᵥ w = a) (m : ℕ) :
    Realizes f m (move z T (line w)) T := by
  let D : Matrix X (Fin 1) ℝ := Matrix.of fun _ _ => 1
  refine ⟨Fin 1,Fin 1,inferInstance,inferInstance,D,D,fun _ => 1,?_,?_,?_,?_,?_⟩
  · have hd := D.rank_le_card_width
    rw [Fintype.card_fin] at hd
    exact hd.trans (Nat.one_le_iff_ne_zero.mpr (by positivity))
  · intro x
    simp [D,dotProduct]
  · intro x
    simp [D,dotProduct]
  · intro v
    simp [Moment.test]
  · intro y hy x i
    rw [one_mulVec,hf,← hw y hy]
    simp [move,line,D,dotProduct,Matrix.mul_apply]

end LogRank.RootTable
