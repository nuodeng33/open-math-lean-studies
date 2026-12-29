module

public import LogRank.RootSelectTransform
public import LogRank.ColumnCostCriterion
public import LogRank.GaussianChart

/-! A single exact masked sign representation. The linear decoders are contractions on average over anchors. -/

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

def Realizes (f : X → Y → Bool) (u : ℕ) (z : Matrix Y I ℝ) (T : Finset Y) : Prop :=
  ∃ (Z U : Type) (_ : Fintype Z) (_ : Fintype U)
    (C : Matrix X Z ℝ) (D : Matrix X U ℝ) (A : X → Matrix U I ℝ),
    C.rank ≤ 2^u ∧ (∀ x, C x ⬝ᵥ C x = 1) ∧ (∀ i, D i ⬝ᵥ D i ≤ 1) ∧
    (∀ v : I → ℝ, mean (fun x => Moment.test (A x) v) ≤ v ⬝ᵥ v) ∧
    ∀ y ∈ T, ∀ x i, (A x *ᵥ z y) ⬝ᵥ D i = Paths.signed f i y * (C x ⬝ᵥ C i)

omit [Fintype Y] in
theorem Realizes.sub (h : Realizes f u z T) (hs : S ⊆ T) :
    Realizes f u z S := by
  obtain ⟨Z,U,_,_,C,D,A,hr,hc,hd,hm,he⟩ := h
  exact ⟨Z,U,inferInstance,inferInstance,C,D,A,hr,hc,hd,hm,
    fun y hy => he y (hs hy)⟩

omit [Fintype Y] in
theorem Realizes.norm [Nonempty X] (h : Realizes f u z T) (y : Y) (hy : y ∈ T) :
    1 ≤ z y ⬝ᵥ z y := by
  obtain ⟨Z,U,_,_,C,D,A,_,hc,hd,hm,he⟩ := h
  apply le_trans _ (hm (z y))
  rw [← PairLaw.const (X := X) 1]
  apply PairLaw.mono
  intro i
  have hp := Angle.cs (A i *ᵥ z y) (D i)
  rw [he y hy i i,hc,mul_one,_root_.LogRank.Angle.sign_square] at hp
  exact hp.trans (mul_le_of_le_one_right (Angle.nn _) (hd i))

end LogRank.RootTable
