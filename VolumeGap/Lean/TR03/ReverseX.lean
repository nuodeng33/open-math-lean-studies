module

public import TR03.ReverseBlock
import Mathlib.Tactic.Positivity

/-! Transfer the balanced inverse trace to the full orientation through
the selected block. The full orientation is chosen before either subset. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03.Reverse
open Matrix Finset
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {A : Sq ι} {B : Sq κ} {r n k : ℕ} {γ δ : ℝ}

omit [Fintype ι] [Fintype κ] in
theorem restrict_block (hA : A.PosDef) (hB : B.PosDef)
    (f : κ ↪ ι) (hg : 0 < γ) (hf : (A.submatrix f f - γ • B).PosSemidef)
    (J : Pick κ r) :
    ∃ I : Pick ι r, γ * invTrace A I.val ≤ invTrace B J.val := by
  let g : J.val → ι := fun i => f i.val
  have hi : Function.Injective g := f.injective.comp Subtype.val_injective
  have hc : (univ.image g).card = r := by
    rw [card_image_of_injective _ hi,card_univ,Fintype.card_coe,J.property]
  refine ⟨⟨univ.image g,hc⟩,?_⟩
  change γ * invTrace A (univ.image g) ≤ invTrace B J.val
  rw [invTrace_image _ hi]
  exact cost_scaled (pos_principal hB J.val) (hA.submatrix hi) hg
    (hf.submatrix (Subtype.val : J.val → κ))

/-- The x estimate for every admissible active set. -/
theorem bound_x {S : Finset (Fin (2*r))} {μ : Fin (2*r) → ℝ} (hμ : Positive μ)
    (e : S ↪ Fin n) (hr : 0 < r) (hn : 2*r < n) (hk : k+r=n)
    (hh : 2*S.card ≤ 3*r) (hd : 0 < δ)
    (ht : ∀ i ∉ S, ((r:ℝ)/(28*n)) * μ i ≤ δ) :
    ((r:ℝ)/(28*n)) * x k (recip (inflate e (fun i => μ i.val) δ)) ≤
        x r (recip μ) := by
  have hn' : 0 < n := by omega
  have hg : 0 < (r:ℝ)/(28*n) := by positivity
  have hnew : Positive (inflate e (fun i => μ i.val) δ) :=
    inflated_pos _ (fun i => hμ i.val) hd
  have hi : k+r=Fintype.card (Fin n) := by rwa [Fintype.card_fin]
  obtain ⟨V,hV⟩ := (le_x_compl (recip_pos hnew) hi _).mp le_rfl
  rw [recip_recip] at hV
  obtain ⟨f,W,hf⟩ := choose_block hμ e V hr hn hh hd.le ht
  have hm : r+r=Fintype.card (Fin (2*r)) := by rw [Fintype.card_fin]; omega
  obtain ⟨J,hJ⟩ := (x_le_compl (recip_pos hμ) hm _).mp le_rfl W
  rw [recip_recip] at hJ
  obtain ⟨I,hI⟩ := restrict_block (gram_pos hnew V) (gram_pos hμ W) f hg hf J
  exact (mul_le_mul_of_nonneg_left (hV I) hg.le).trans (hI.trans hJ)

end TR03.Reverse
