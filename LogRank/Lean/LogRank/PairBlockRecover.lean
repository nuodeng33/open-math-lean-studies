module

public import LogRank.PairBlockMap

/-! Exact recovery of every block of the table, with independent projections on the two sides. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PairBlock

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real Moment JointPick PairLaw PairBand PairMoment
variable {a b c p δ ε t α β μ : ℝ}

variable [Fintype X] [Fintype Y] [Fintype Z] [Fintype I] [Fintype J]

variable {D v b₀ : Matrix X J ℝ} {E u a₀ : Matrix Y I ℝ}
  {A : Matrix Y Z ℝ} {B : Matrix X Z ℝ} {P : Matrix J J ℝ} {Q : Matrix I I ℝ}

omit [Fintype I] [Fintype J] in
theorem average (E : Matrix Y I ℝ) (D : Matrix X J ℝ)
    (A : Matrix Y Z ℝ) (B : Matrix X Z ℝ) (i : I) (j : J) :
    (combine E A * (combine D B)ᵀ) i j =
      mean (fun y => E y i * mean (fun x => D x j * (A y ⬝ᵥ B x))) := by
  rw [Matrix.mul_apply]
  simp only [combine,transpose_apply,of_apply,dotProduct,Finset.mul_sum,sum_out]
  apply sum_congr rfl
  intro k _
  rw [← times']
  apply eq_of
  intro y
  rw [← times,← times]
  exact eq_of fun x => by ring

theorem recover {x : X} {y : Y}
    (hD : Recovers b₀ v D b) (hE : Recovers a₀ u E a)
    (hc : ∀ j i, A j ⬝ᵥ B i = t * (a₀ j ⬝ᵥ a₀ y) * (b₀ i ⬝ᵥ b₀ x))
    (Q : Matrix I I ℝ) (P : Matrix J J ℝ) :
    pack Q E A * (pack P D B)ᵀ =
      Matrix.of (fun k l => t * (Q *ᵥ u y) k * (P *ᵥ v x) l) := by
  have hh (k : I) (l : J) : (combine E A * (combine D B)ᵀ) k l = t * u y k * v x l := by
    rw [average,← hE.recover y k,← hD.recover x l,← times t,← times']
    apply eq_of
    intro j
    rw [← times,← times]
    exact eq_of fun i => by rw [hc];ring
  rw [pack,pack,transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (combine E A),
    ← Matrix.mul_assoc]
  ext k l
  simp only [of_apply,Matrix.mul_apply,transpose_apply,hh,mulVec,dotProduct,
    Finset.mul_sum,Finset.sum_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

end LogRank.PairBlock
