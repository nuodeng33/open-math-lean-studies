module

public import LogRank.PairBlockAffine

/-! Always remove the exceptional labels. The additional projection on each remaining neighborhood is optional. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PairCut

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real Moment JointPick PairLaw PairBand PairMoment PairBlock
variable {a b c p δ ε t α β μ : ℝ}

variable [Fintype X] [Fintype Y] [Fintype Z] {f : X → Y → Bool} {w : Bool}
  {u : Matrix Y Z ℝ} {Q : X → Matrix Z Z ℝ}

structure Cuts (f : X → Y → Bool) (w : Bool) (p δ : ℝ)
    (u : Matrix Y Z ℝ) (Q : X → Matrix Z Z ℝ) : Prop where
  proj : ∀ i, Ortho (Q i)
  zero : ∀ i ∉ good f w p δ, Q i = 0
  loss : ∀ i ∈ good f w p δ,
    Moment.avg (PairLaw.near f w i) (fun y => test (1-Q i) (u y)) ≤ 2*δ^2

structure LocalCuts (f : X → Y → Bool) (w : Bool) (p δ a : ℝ)
    (u : Matrix Y Z ℝ) (Q : X → Matrix Z Z ℝ) : Prop extends Cuts f w p δ u Q where
  control : ∀ i ∈ good f w p δ, Local u (PairLaw.near f w i) (Q i) a (δ^2)

theorem null (Z : Type) [Fintype Z] : Ortho (0 : Matrix Z Z ℝ) :=
  ⟨transpose_zero,Matrix.zero_mul _⟩

def direct (Z : Type) [Fintype Z] (f : X → Y → Bool) (w : Bool) (p δ : ℝ) (i : X) :
    Matrix Z Z ℝ := if i ∈ good f w p δ then 1 else 0

theorem plain (f : X → Y → Bool) (w : Bool) (p δ : ℝ) (u : Matrix Y Z ℝ) :
    Cuts f w p δ u (direct Z f w p δ) := by
  refine ⟨fun i => ?_,fun i hi => by simp [direct,hi],fun i hi => ?_⟩
  · unfold direct
    split
    · exact ⟨transpose_one,Matrix.one_mul _⟩
    exact null _
  simp [direct,hi,Moment.avg,test]
  positivity

theorem choose [Nonempty Y] (hf : Surface f w p δ n) (hu : Band u a μ (δ^2) n) :
    ∃ Q, LocalCuts f w p δ a u Q := by
  have hh (i : X) : ∃ R : Matrix Z Z ℝ, Ortho R ∧
      (i ∉ good f w p δ → R = 0) ∧
      (i ∈ good f w p δ → Local u (PairLaw.near f w i) R a (δ^2)) := by
    by_cases he : i ∈ good f w p δ
    · obtain ⟨R,h⟩ := hu.restrict (hf.large he).1
      exact ⟨R,h.ortho,fun hn => False.elim (hn he),fun _ => h⟩
    exact ⟨0,null _,fun _ => rfl,fun h => False.elim (he h)⟩
  choose Q hQ using hh
  exact ⟨Q,⟨fun i => (hQ i).1,fun i => (hQ i).2.1,fun i hi => ((hQ i).2.2 hi).loss⟩,
    fun i => (hQ i).2.2⟩

end LogRank.PairCut
