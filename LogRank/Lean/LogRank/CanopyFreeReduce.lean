module

public import LogRank.CanopyFreeOutput

/-! Compress the incoming and outgoing coordinates separately and preserve the fixed-input tails. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.CanopyFree

open Finset Real Matrix Jet Moment Module Compression Canopy
open scoped Classical
variable {K d e g p m n : ℕ} {R a b δ : ℝ}

variable {H L Z Y : Type} [Fintype H] [Fintype L] [Fintype Z]
    {U : Finset Y} {x : Y → H → ℝ} {Q : Matrix Z (H × L) ℝ}
    {A B P D : Matrix L L ℝ}

variable {W : Angle.Functions H} {V : Angle.Functions Z}
    {F : Angle.Frame W} {G : Angle.Frame V}

def reduce (F : Angle.Frame W) (G : Angle.Frame V) (Q : Matrix Z (H × L) ℝ) :=
  (G.Bᵀ * Q) * kronecker F.B (1 : Matrix L L ℝ)

theorem reduce_short (hQ : Contractive Q) (F : Angle.Frame W) (G : Angle.Frame V) :
    Contractive (reduce F G Q) := by
  exact dim_compose (dim_compose (dim_frame_basis G).trans hQ)
    (adv_contract_kron (dim_frame_basis F) (fun y => by simp [test]))

theorem reduce_test (F : Angle.Frame W) (G : Angle.Frame V) (Q : Matrix Z (H × L) ℝ)
    (u : H → ℝ) (v : L → ℝ) :
    test (reduce F G Q) (tens (F.Bᵀ *ᵥ u) v) =
      test (G.Bᵀ * Q) (tens (F.op *ᵥ u) v) := by
  rw [reduce,test,← mulVec_mulVec,kron_tens,one_mulVec,mulVec_mulVec]
  rfl

theorem image {D : Matrix H H ℝ} (hD : Contractive D) (hx : ThinCloud K R U x) :
    ThinCloud K R U (fun i => D *ᵥ x i) := by
  refine ⟨hx.nonempty,fun i hi => (hD _).trans (hx.unit i hi),?_⟩
  intro J _ A hA hm
  have hh := hx.tail (A * D) (dim_compose hA hD) ((adv_mass_right hD A).trans hm)
  have h (i : Y) : test A (D *ᵥ x i) = test (A * D) (x i) := by rw [test,mulVec_mulVec]; rfl
  simp_rw [h]
  exact hh

theorem reduce_tail (F : Angle.Frame W) (G : Angle.Frame V)
    (hx : ThinCloud K R U x) (hq : Contractive Q)
    (hc : CanopySplit.Decomp (rightShape Q)ᵀ (R / (K:ℝ)^4000) ((K:ℝ)^2400) A B P D)
    (ha : 0 ≤ R / (K:ℝ)^4000)
    (w : L → ℝ) (hw : w ∈ LinearMap.range P.mulVecLin) (hu : w ⬝ᵥ w ≤ 1) :
    (∑ i ∈ U, if 4/(K:ℝ)^4000 < test (reduce F G Q) (tens (F.Bᵀ *ᵥ x i) w)
      then (1:ℝ) else 0) ≤ (U.card:ℝ) * exp (-(K:ℝ)^200000) := by
  apply le_trans _ (CanopySplit.middle_tail (image (dim_frame_short F) hx) hq hc ha w hw hu)
  refine sum_le_sum fun i _ => ?_
  rw [reduce_test]
  have hh : test (G.Bᵀ * Q) (tens (F.op *ᵥ x i) w) ≤ test Q (tens (F.op *ᵥ x i) w) := by
    rw [test,← mulVec_mulVec]
    exact (dim_frame_basis G).trans _
  split
  · rename_i h
    rw [ite_eq_left (h.trans_le hh)]
  split <;> norm_num

end LogRank.CanopyFree
