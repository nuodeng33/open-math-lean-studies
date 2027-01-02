module

public import LogRank.HelioSupport
public import LogRank.HelioBand

/-! The sample covariance and the covariance after turning a product. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Helio

open Finset Matrix Jet Compression Square Square.Fast Square.Fast.Brook Square.Fast.Sobolev
open scoped Classical
variable {Z I J X : Type} [Fintype Z] [Fintype I] [Fintype J]
    {d n N i j l : ℕ} {u v : Coef Z d} {a b c : ℝ}

variable {V : Matrix I J ℝ} {M : Matrix I (I × I) ℝ}

private theorem gram_pair (A : Matrix I J ℝ) (x : I → ℝ) :
    x ⬝ᵥ (A * Aᵀ) *ᵥ x = en (Aᵀ *ᵥ x) := by
  rw [← mulVec_mulVec,adjoint]
  rfl

theorem Rotation.psd (h : Rotation V M) :
    let T := Exchange.turn (Vᵀ * M)
    ((8:ℝ) • (V * Vᵀ) - T * Tᵀ).PosSemidef := by
  intro T
  apply Mica.psd_of
  · rw [transpose_sub,transpose_smul,transpose_mul,transpose_transpose,
      transpose_mul,transpose_transpose]
  intro x
  rw [sub_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul,gram_pair,gram_pair]
  exact sub_nonneg.mpr (h x)

theorem dominated {U : Matrix I I ℝ} {C : Matrix I J ℝ} (hc : Cost C a) (ha : 0 ≤ a)
    (he : U*C = V) : (a • (U * Uᵀ) - V * Vᵀ).PosSemidef := by
  apply Mica.psd_of
  · rw [transpose_sub,transpose_smul,transpose_mul,transpose_transpose,
      transpose_mul,transpose_transpose]
  intro x
  rw [sub_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul,gram_pair,gram_pair,
    ← he,transpose_mul,← mulVec_mulVec]
  exact sub_nonneg.mpr (hc.transp ha _)

theorem slab_dominance (v : Coef Z d) (hj : j ≤ N) (w : Fin n → Coef Z d)
    (hw : ∀ k, Arc.G v N j *ᵥ w k = w k) (hn : ∀ k, en (w k) ≤ 1) (c : ℝ) :
    let V := Mica.slab kernel (fun k => down Z d *ᵥ w k) c
    ((8 * (n:ℝ) * c^2 * ((16:ℝ)^j)^2) • (kernel v * (kernel v)ᵀ) - V * Vᵀ).PosSemidef := by
  intro V
  obtain ⟨C,he,hc⟩ := slab_support v hj w hw hn c
  exact dominated hc (by positivity) he

theorem direction_central (hv : central v) (hj : j ≤ N) {w : Coef Z d}
    (hw : Arc.G v N j *ᵥ w = w) : central (down Z d *ᵥ w) := by
  obtain ⟨B,he,_⟩ := Arc.G_origin v hj
  have hp : kernel v *ᵥ B *ᵥ w = w := by rw [mulVec_mulVec,he,hw]
  have hd (z : Coef Z d) : down Z d *ᵥ up Z d *ᵥ z = z := by
    rw [mulVec_mulVec,Sobolev.right,one_mulVec]
  rw [← hp]
  simp only [kernel,← mulVec_mulVec,hd]
  exact hv.hankel _

theorem selected_rotation {z : Fin n → X} {f : X → Coef Z d}
    (hv : central v) (hj : j ≤ N) (hw : ∀ k, Arc.G v N j *ᵥ f (z k) = f (z k))
    (c : ℝ) :
    Rotation (Mica.slab (fun x => kernel (down Z d *ᵥ f x)) z c) (product Z d) :=
  Rotation.slab (U := fun x => kernel (down Z d *ᵥ f x)) (z := z)
    (fun k => kernel_rotation (direction_central hv hj (hw k))) c

end LogRank.Helio
