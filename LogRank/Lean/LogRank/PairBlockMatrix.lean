module

public import LogRank.PairBlockInterpolation

/-! Write the Gram matrix of a rectangular block family using weighted outer products. -/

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

variable (F : X → Y → ℝ) (r : X → Matrix Y I ℝ) (l : Y → Matrix X J ℝ)

def table : Matrix (X × I) (Y × J) ℝ :=
  Matrix.of fun i j => F i.1 j.1 * r i.1 j.1 i.2 * l j.1 i.1 j.2

def coefficient (i x : X) (y : Y) := F i y * F x y * (l y i ⬝ᵥ l y x)

def moment (i x : X) := outer (r i) (r x) (coefficient F l i x)

def energy := mean (fun i => mean fun y =>
  F i y ^ 2 * (r i y ⬝ᵥ r i y) * (l y i ⬝ᵥ l y i))

def fourth := mean fun x => mean fun i => mass (moment F r l i x)

omit [Fintype X] [Fintype I] in
theorem entry [Nonempty Y] (i x : X) (j k : I) :
    (table F r l * (table F r l)ᵀ) (i,j) (x,k) =
      Fintype.card Y * moment F r l i x j k := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type,moment,PairMoment.outer,of_apply,← sum_eq]
  refine sum_congr rfl fun y _ => ?_
  simp only [table,of_apply,transpose_apply,coefficient,dotProduct,Finset.mul_sum,
    Finset.sum_mul]
  exact sum_congr rfl fun m _ => by ring

variable [Nonempty X] [Nonempty Y]

theorem second_eq :
    mass (table F r l) = Fintype.card X * (Fintype.card Y:ℝ) * energy F r l := by
  have hm : Fintype.card X * (Fintype.card Y:ℝ) * energy F r l =
      ∑ i, ∑ y, F i y ^ 2 * (r i y ⬝ᵥ r i y) * (l y i ⬝ᵥ l y i) := by
    rw [energy,mul_assoc,← times,← sum_eq]
    simp_rw [← sum_eq]
  rw [hm,mass_sum,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  simp only [Fintype.sum_prod_type,table,of_apply,dotProduct,Finset.mul_sum,
    Finset.sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring

theorem fourth_eq :
    mass (table F r l * (table F r l)ᵀ) =
      (Fintype.card X * (Fintype.card Y:ℝ))^2 * fourth F r l := by
  have hm : Fintype.card X * (Fintype.card X:ℝ) * fourth F r l =
      ∑ i, ∑ x, mass (moment F r l i x) := by
    rw [fourth,PairLaw.swap,mul_assoc,← times,← sum_eq]
    simp_rw [← sum_eq]
  rw [mul_pow,mul_comm ((Fintype.card X:ℝ)^2),mul_assoc,sq (Fintype.card X:ℝ),hm]
  simp only [mass_sum,Fintype.sum_prod_type,entry,mul_pow,Finset.mul_sum]
  exact sum_congr rfl fun i _ => sum_comm

end LogRank.PairBlock
