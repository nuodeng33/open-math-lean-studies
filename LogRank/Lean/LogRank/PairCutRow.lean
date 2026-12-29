module

public import LogRank.PairCutChoice

/-! The energy of the projected column data stays large inside the neighborhood of each retained row. -/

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

omit [Fintype X] in
theorem on_edges (f : X → Y → Bool) (w : Bool) (i : X) (g : Y → ℝ) :
    mean (fun y => hit f w i y * g y) =
      deg f w univ i * Moment.avg (PairLaw.near f w i) g := by
  rw [hit_eq f w i,on_set,near_mass]

omit [Fintype X] in
theorem sample [Nonempty Y] (hu : Band u a μ ε n) {S : Finset Y}
    (hs : PairLaw.tiny n ≤ prob S) :
    μ-ε ≤ Moment.avg S (fun i => u i ⬝ᵥ u i) := by
  have ho : Ortho (1 : Matrix Z Z ℝ) := ⟨transpose_one,Matrix.one_mul _⟩
  have hh := hu.tracks _ (subset_univ _) (PairLaw.nonempty hs)
    (by rw [card_univ];exact big_iff.mp hs) _ _ zero_le_one ho.one
  simp only [one_mulVec,mul_one] at hh
  have hv := hu.energy
  unfold mean at hv
  linarith only [(abs_le.mp hh).1,hv]

theorem Cuts.row [Nonempty Y] (h : Cuts f w p δ u Q) (hf : Surface f w p δ n)
    (hu : Band u a μ (δ^2) n) (hμ : 3*δ^2 ≤ μ)
    (i : X) :
    (p/2*(μ-3*δ^2))*ind (good f w p δ) i ≤
      mean (fun y => hit f w i y * test (Q i) (u y)) := by
  by_cases hi : i ∈ good f w p δ
  · rw [on_edges,ind,ite_eq_left hi,mul_one]
    have he := sample hu (hf.large hi).1
    have hb := h.loss i hi
    have hc : Moment.avg (PairLaw.near f w i) (fun y =>
        test (1-Q i) (u y)+test (Q i) (u y)) =
        Moment.avg (PairLaw.near f w i) (fun y => u y ⬝ᵥ u y) :=
      avg_congr fun _ _ => (h.proj i).split _
    rw [avg_add] at hc
    apply mul_le_mul _ _ (sub_nonneg.mpr hμ) (deg_nn _ _ _ _)
    · linarith only [(bounds hi).1,mul_le_mul_of_nonneg_right hf.small hf.pos.le,hf.pos]
    linarith only [he,hb,hc]
  rw [ind,ite_eq_right hi,mul_zero]
  exact nn_of fun y => mul_nonneg (hit_nn _ _ _ _) (test_nonneg _ _)

end LogRank.PairCut
