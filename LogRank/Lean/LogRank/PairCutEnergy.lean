module

public import LogRank.PairCutLoss

/-! Surviving edges carry a lower bound on the energy of the actual block matrix after the two independent cuts. -/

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
variable [Fintype I] {v : Matrix X I ℝ} {P : Y → Matrix I I ℝ}

def edge (f : X → Y → Bool) (w : Bool) (u : Matrix Y Z ℝ) (v : Matrix X I ℝ)
    (Q : X → Matrix Z Z ℝ) (P : Y → Matrix I I ℝ) :=
  mean fun i => mean fun y => hit f w i y * test (Q i) (u y) * test (P y) (v i)

variable [Nonempty X] [Nonempty Y]

theorem before (hf : Surface f w p δ n)
    (hu : Band u a μ (δ^2) n) (hv : Band v b μ (δ^2) n)
    (hq : Cuts f w p δ u Q) (hμ : 3*δ^2 ≤ μ) :
    p/2*(μ-3*δ^2)*(μ-4*δ) ≤
    mean (fun i => mean (fun y => hit f w i y * test (Q i) (u y) * (v i ⬝ᵥ v i))) := by
  apply (mul_le_mul_of_nonneg_left (retain hf hv)
    (mul_nonneg (half_pos hf.pos).le (sub_nonneg.mpr hμ))).trans
  rw [← times]
  apply PairLaw.mono
  intro i
  rw [← mul_assoc,times']
  exact mul_le_mul_of_nonneg_right (hq.row hf hu hμ _) (nn _)

theorem after (hf : Surface f w p δ n)
    (hu : Band u a μ (δ^2) n) (hv : Band v b μ (δ^2) n)
    (hq : Cuts f w p δ u Q) (hp : Cuts (Function.swap f) w p δ v P)
    (hμ : 3*δ^2 ≤ μ) :
    p/2*(μ-3*δ^2)*(μ-4*δ)-10*δ*p ≤ edge f w u v Q P := by
  have ht := hp.total hf.swap hv.unit
  rw [PairLaw.swap] at ht
  rw [sub_le_iff_le_add]
  apply (before hf hu hv hq hμ).trans
  apply le_trans _ (add_le_add_right ht _)
  rw [edge,← plus]
  apply PairLaw.mono
  intro i
  rw [← plus]
  apply PairLaw.mono
  intro y
  have h := mul_le_of_le_one_right (hit_nn f w i y) (((hq.proj i).short _).trans (hu.unit y))
  have hh := mul_le_mul_of_nonneg_right h (test_nonneg (1-P y) (v i))
  rw [← (hp.proj y).split (v i),mul_add]
  rw [add_comm]
  exact add_le_add_right hh _

end LogRank.PairCut
