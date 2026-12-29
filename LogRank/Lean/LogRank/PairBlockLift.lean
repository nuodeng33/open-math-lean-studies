module

public import LogRank.PairBlockRecover

/-! A factorization on pairs of cells controls every pair of column and row projections. The parameter bounds the squared length on either side. -/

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

def Lift (F : X → Y → ℝ) (b₀ : Matrix X J ℝ) (a₀ : Matrix Y I ℝ) (c : ℝ) : Prop :=
  ∃ (Z : Type) (_ : Fintype Z) (A : X → Matrix Y Z ℝ) (B : Y → Matrix X Z ℝ),
    (∀ i j, A i j ⬝ᵥ A i j ≤ c) ∧ (∀ y x, B y x ⬝ᵥ B y x ≤ c) ∧
    ∀ i y j x, A i j ⬝ᵥ B y x = F i y * (a₀ j ⬝ᵥ a₀ y) * (b₀ x ⬝ᵥ b₀ i)

def flatPack (Q : X → Matrix I I ℝ) (E : Matrix Y I ℝ) (A : X → Matrix Y Z ℝ) :
    Matrix (X × I) Z ℝ := Matrix.of fun i => pack (Q i.1) E (A i.1) i.2

def restrictTo (Q : X → Matrix I I ℝ) (u : Matrix Y I ℝ) := fun i => PairBand.send (Q i) u

variable [Nonempty X] [Nonempty Y]

theorem cost {Q : X → Matrix I I ℝ} {A : X → Matrix Y Z ℝ}
    (h : Recovers a₀ u E a) (ha : 0 < a)
    (hq : ∀ i, Ortho (Q i)) (hv : ∀ i j, A i j ⬝ᵥ A i j ≤ c) :
    a * mass (flatPack Q E A) ≤ Fintype.card X*(2*c) := by
  rw [flatPack,cardinal (fun i => pack (Q i) E (A i)),mul_left_comm,← times]
  exact mul_le_mul_of_nonneg_left (PairLaw.cap (fun i => pack_cost h.flat ha
    (hq i) (hv i))) (Nat.cast_nonneg _)

theorem Lift.estimate {F : X → Y → ℝ} (h : Lift F b₀ a₀ c)
    {P : Y → Matrix J J ℝ} {Q : X → Matrix I I ℝ}
    (hD : Recovers b₀ v D b) (hE : Recovers a₀ u E a)
    (ha : 0 < a) (hb : 0 < b) (hp : ∀ y, Ortho (P y)) (hq : ∀ i, Ortho (Q i)) :
    a*b*(energy F (restrictTo Q u) (restrictTo P v))^3 ≤
       (2*c)*(2*c)*fourth F (restrictTo Q u) (restrictTo P v) := by
  obtain ⟨Z,_,R,T,hR,hT,he⟩ := h
  apply bound _ _ _ ha.le hb.le (cost hE ha hq hR) (cost hD hb hp hT)
  ext ⟨i,l⟩ ⟨y,m⟩
  exact (congrArg (fun M => M l m) (recover hD hE (he i y) (Q i) (P y))).symm

end LogRank.PairBlock
