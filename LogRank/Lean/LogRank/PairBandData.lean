module

public import LogRank.PairBandInverse

/-! Measure the spectral cost by the reciprocal upper scale. The original data reconstruct the retained vectors by an exact average. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PairBand

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real Moment JointPick PairLaw BinaryGrowth
variable {a b c p δ ε t α β μ : ℝ}

variable [Fintype Z] {P Q M : Matrix Z Z ℝ} {z : Matrix X Z ℝ}
variable [Fintype X] {S : Finset X}

def Flat (z : Matrix X Z ℝ) (a : ℝ) : Prop :=
  ∀ v : Z → ℝ, mean (fun i => (v ⬝ᵥ z i)^2) ≤ a*(v ⬝ᵥ v)

structure Recovers (z u D : Matrix X Z ℝ) (a : ℝ) : Prop where
  flat : Flat D (2/a)
  recover : ∀ i j, mean (fun x => D x j * (z x ⬝ᵥ z i)) = u i j

structure Band (u : Matrix X Z ℝ) (a b ε : ℝ) (n : ℕ) : Prop where
  pos : 0 < a
  unit : UnitRows u
  energy : b ≤ mean (fun x => u x ⬝ᵥ u x)
  flat : Flat u a
  tracks : Tracks u univ n ε

theorem flat_of (hs : Pᵀ = P) (hh : limit (P * StatePick.avg z univ * P) a) :
    Flat (send P z) a := by
  intro v
  have hv := hh v
  rw [quad,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec v P,← mulVec_transpose,hs] at hv
  have he := ray z univ (P *ᵥ v)
  change quad (StatePick.avg z univ) (P *ᵥ v) ≤ _ at hv
  rw [he] at hv
  apply le_trans _ hv
  apply avg_mono
  intro x _
  change (v ⬝ᵥ P *ᵥ z x)^2 ≤ _
  rw [dotProduct_mulVec,← mulVec_transpose,hs]

theorem inverse (hs : Mᵀ = M) (he : M * StatePick.avg z univ = P)
    (hl : limit (M * StatePick.avg z univ * M) (2/a)) :
    Recovers z (send P z) (send M z) a := by
  refine ⟨flat_of hs hl,?_⟩
  intro i j
  change _ = (P *ᵥ z i) j
  rw [← he,← mulVec_mulVec,kernel]
  simp only [mean,send,of_apply,mulVec,dotProduct,covariance,avg_sum,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro l _
  simp only [Finset.sum_mul,avg_sum]
  apply sum_congr rfl
  intro k _
  rw [mul_comm (Moment.avg _ _),← avg_mul,← avg_mul]
  exact avg_congr fun _ _ => by ring

end LogRank.PairBand
